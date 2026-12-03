import Dec03.Native449a1b84
import Dec03.EfficientHigh
open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
namespace FifthStrict.Resumed449
set_option maxHeartbeats 0
set_option maxRecDepth 131072
def b : Box := [(56593902016227524,75458536021636699),(222838489188895868,226375608064910089),(169781706048682566,226375608064910089),(0,21757574346970226),(-17221764975064777,0),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-21757574346970227,0),(-17221764975064777,0)]
def rule : FullHigh.Rule := .corner [⟨⟨38539066306511872,[7, 8, 1, 6, 0]⟩,.terminal⟩,⟨⟨16383985213773568,[1, 5, 6, 0, 7, 2]⟩,.terminal⟩,⟨⟨17134542517642496,[8, 1, 5, 4, 0, 7]⟩,.terminal⟩] (.branch (0,0) .done .done)
theorem check : EfficientHigh.check rule b = true := by decide +kernel
theorem area (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : Endpoint.NativeInside p b) :
    U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq rule b).symm.trans check) hit
def rest := Native449a1b84.retained.drop 1
theorem split_list : Native449a1b84.retained = (44,b) :: rest := rfl
theorem cover (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p Native449a1b84.bxb1_84) :
    U4 < normArea5 p w ∨ ∃ i z, (i,z) ∈ rest ∧ Endpoint.NativeInside p z := by
  rcases Native449a1b84.cover p w hit with strict | ⟨i,z,listed,inside⟩
  · exact .inl strict
  · rw [split_list,List.mem_cons] at listed
    rcases listed with same | remaining
    · cases same
      exact .inl (area p w inside)
    · exact .inr ⟨i,z,remaining,inside⟩
theorem ids : rest.map Prod.fst = [59,63,83] := rfl
#print axioms area
#print axioms cover
end FifthStrict.Resumed449
