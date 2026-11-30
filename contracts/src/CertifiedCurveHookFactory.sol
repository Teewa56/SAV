// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {BernsteinCert} from "./BernsteinCert.sol";
import {CertifiedCurveHook} from "./CertifiedCurveHook.sol";
import {IPoolManager} from "@uniswap/v4-core/interfaces/IPoolManager.sol";
import {Currency} from "@uniswap/v4-core/types/Currency.sol";

/// @notice CREATE2 salt search and deployment helper for SAV's required v4 hook bits.
/// @dev The factory is the hook's owner; original deployers can seed only hooks
///      they created through seedReservesFor.
contract CertifiedCurveHookFactory {
    error InvalidSearchLimit();
    error SaltNotFound();
    error InvalidSalt();
    error UnknownHook();

    uint160 private constant HOOK_MASK = (1 << 14) - 1;
    uint160 private constant REQUIRED_BITS = 0x2a88;

    struct DeployParams {
        IPoolManager manager;
        Currency currency0;
        Currency currency1;
        BernsteinCert.Piece[] pieces;
        BernsteinCert.SlopeBounds bounds;
        uint16 parameterBits;
        uint16 guardBits;
        uint256 feeNumerator;
        uint256 feeDenominator;
    }

    mapping(address hook => address creator) public creatorOf;

    event HookDeployed(address indexed creator, address indexed hook, bytes32 salt);

    function findSalt(DeployParams calldata params, uint256 maxIterations)
        external
        view
        returns (bytes32 salt, address predicted)
    {
        if (maxIterations == 0) revert InvalidSearchLimit();
        bytes memory initCode = _initCode(params);
        bytes32 codeHash = keccak256(initCode);
        for (uint256 i; i < maxIterations; ++i) {
            salt = bytes32(i);
            predicted = _predict(salt, codeHash);
            if ((uint160(predicted) & HOOK_MASK) == REQUIRED_BITS) return (salt, predicted);
        }
        revert SaltNotFound();
    }

    function deploy(DeployParams calldata params, bytes32 salt)
        external
        returns (CertifiedCurveHook hook)
    {
        bytes memory initCode = _initCode(params);
        address predicted = _predict(salt, keccak256(initCode));
        if ((uint160(predicted) & HOOK_MASK) != REQUIRED_BITS) revert InvalidSalt();
        address created;
        assembly ("memory-safe") {
            created := create2(0, add(initCode, 0x20), mload(initCode), salt)
        }
        if (created == address(0) || created != predicted) revert SaltNotFound();
        hook = CertifiedCurveHook(payable(created));
        creatorOf[created] = msg.sender;
        emit HookDeployed(msg.sender, created, salt);
    }

    function seedReservesFor(CertifiedCurveHook hook, uint256 x, uint256 y) external {
        if (creatorOf[address(hook)] != msg.sender) revert UnknownHook();
        hook.seedReserves(x, y);
    }

    function _initCode(DeployParams calldata params) private pure returns (bytes memory) {
        return abi.encodePacked(
            type(CertifiedCurveHook).creationCode,
            abi.encode(
                params.manager,
                params.currency0,
                params.currency1,
                params.pieces,
                params.bounds,
                params.parameterBits,
                params.guardBits,
                params.feeNumerator,
                params.feeDenominator
            )
        );
    }

    function _predict(bytes32 salt, bytes32 initCodeHash) private view returns (address) {
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, initCodeHash)))));
    }
}
