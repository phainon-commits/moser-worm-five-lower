import Coverage.Inline
namespace WormCoverage

theorem inlineBranchChecked (root lo hi : Box) (axis : Nat) (value : Int)
    (left right : InlineCover)
    (subboxes : split root axis value = some (lo,hi))
    (l : left.valid lo = true) (r : right.valid hi = true) :
    (InlineCover.branch axis value left right).valid root = true := by
  simp [InlineCover.valid, subboxes, l, r]

theorem inlineRowsCons (row : InlineRow) (rows : List InlineRow)
    (one : row.tree.valid row.source = true) (rest : validInlineRows rows = true) :
    validInlineRows (row :: rows) = true := by
  unfold validInlineRows at rest ⊢
  simpa only [List.all_cons, one, rest, Bool.and_self]

theorem inlineRowsAppend (a b : List InlineRow) :
    validInlineRows (a ++ b) = (validInlineRows a && validInlineRows b) := by
  simp [validInlineRows, List.all_append]

end WormCoverage
