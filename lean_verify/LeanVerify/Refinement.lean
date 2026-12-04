import LeanVerify.Correctness
namespace LeanVerify
def faradInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (faradMint faradInit 2 (2 * faradUnitCostWei)).isSome = true := by decide
example : faradMint { faradInit with locked := 2 } 1 faradUnitCostWei = none := by decide
example : faradAcceptOwner faradInit 0 = none := by decide
end LeanVerify
