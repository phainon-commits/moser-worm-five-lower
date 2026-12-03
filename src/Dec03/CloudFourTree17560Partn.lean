import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17560
def cn00 : Cut := ⟨17560,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-4079545190056918),(-12916323731298583,-11839963420357035),(-8159090380113836,-4079545190056918),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨24458310866253397,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6310683755970369,[2, 7, 10, 1, 12, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12171805514550502,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8478200181977572,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20638593719176094,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨17560,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-4079545190056918),(-12916323731298583,-11839963420357035),(-4079545190056918,0),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨24458310866253397,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6310683755970369,[2, 7, 10, 1, 12, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12171805514550502,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8478200181977572,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20638593719176094,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨17560,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-4079545190056918),(-12916323731298583,-11839963420357035),(-8159090380113836,0),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-4079545190056918) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-4079545190056918) splitn0 arean00 arean01
def cn10 : Cut := ⟨17560,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,0),(-12916323731298583,-11839963420357035),(-8159090380113836,-4079545190056918),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨24458310866253397,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6310683755970369,[2, 7, 10, 1, 12, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12171805514550502,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8478200181977572,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal)) .terminal)⟩,⟨⟨20638593719176094,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨17560,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,0),(-12916323731298583,-11839963420357035),(-4079545190056918,0),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨24458310866253397,[0, 2, 7, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6310683755970369,[2, 7, 10, 1, 12, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12171805514550502,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8478200181977572,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20638593719176094,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨17560,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,0),(-12916323731298583,-11839963420357035),(-8159090380113836,0),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-4079545190056918) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-4079545190056918) splitn1 arean10 arean11
def cn : Cut := ⟨17560,[(58951981266903670,61310060517579817),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,0),(-12916323731298583,-11839963420357035),(-8159090380113836,0),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-4079545190056918) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-4079545190056918) splitn arean0 arean1
end FifthStrict.CloudFourTree17560
