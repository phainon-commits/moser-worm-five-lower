import Coverage.Historical.Later

namespace WormCoverage.Historical.Later

abbrev Ledger := SourceId → Option Box

def member (x : Nat → ℝ) (ledger : Ledger) : Prop :=
  ∃ id b, ledger id = some b ∧ inBox nativeReal x 0 b

/-- The lookup obligations state that every input identity is passed through
(with possible renumbering), or has a typed patch whose surviving identities
are in the actual next ledger. -/
def AddressLink (before after : Ledger) (patches : List VerifiablePatch) : Prop :=
  ∀ id b, before id = some b →
    (∃ nextId, after nextId = some b) ∨
    ∃ p ∈ patches, p.originalId = id ∧ p.originalBox = b ∧
      (∀ entry ∈ p.remains, after entry.1 = some entry.2)

theorem bound_ledger_stage (x : Nat → ℝ) (before after : Ledger)
    (account : Account) (patches : List VerifiablePatch)
    (source : AddressLink before after patches) (passes : patches.all (check account) = true)
    (pointHere : member x before) (exclude : Prop)
    (meaning : ∀ p ∈ patches, holdsSome nativeReal x (taken p) → exclude) :
    exclude ∨ member x after := by
  obtain ⟨id,b,lookup,located⟩ := pointHere
  rcases source id b lookup with ⟨j,renamed⟩ | ⟨p,listed,_,geom,next⟩
  · exact .inr ⟨j,b,renamed,located⟩
  · rcases patch_list_transport account x patches passes p listed
        (by simpa [PatchMember,geom] using located) exclude (meaning p listed) with fail | kept
    · exact .inl fail
    · obtain ⟨i,child,hbox,hmem⟩ := kept
      have hm : child ∈ p.remains.map Prod.snd := by
        simpa [boxes] using Array.mem_of_getElem? hbox
      obtain ⟨⟨j,bb⟩,h,e⟩ := List.mem_map.mp hm
      change bb = child at e
      exact .inr ⟨j,bb,next (j,bb) h,e ▸ hmem⟩

def Links (x : Nat → ℝ) (exclude : Prop) (before after : Ledger) : Prop :=
  member x before → exclude ∨ member x after

theorem compose_links (x : Nat → ℝ) (exclude : Prop) (a b c : Ledger)
    (first : Links x exclude a b) (second : Links x exclude b c) :
    Links x exclude a c := fun h => (first h).elim .inl second

#print axioms bound_ledger_stage

end WormCoverage.Historical.Later
