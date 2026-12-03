import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20860
def cn00 : Cut := ⟨20860,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-8159090380113836,-4079545190056918),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨17933011762859153,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11341939881179686,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26127247730061829,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15391674160035969,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1263720503791296,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨20860,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-4079545190056918,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨17933011762859153,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11341939881179686,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26127247730061829,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15391674160035969,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1263720503791296,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨20860,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-8159090380113836,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-4079545190056918) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-4079545190056918) splitn0 arean00 arean01
def cn10 : Cut := ⟨20860,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-8159090380113836,-4079545190056918),(-4305441243766195,0),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def tn10 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) .done .done))) .done) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨20860,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-4079545190056918,0),(-4305441243766195,0),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨17933011762859153,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11341939881179686,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26127247730061829,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15391674160035969,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1263720503791296,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨20860,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-8159090380113836,0),(-4305441243766195,0),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-4079545190056918) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-4079545190056918) splitn1 arean10 arean11
def cn : Cut := ⟨20860,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-8159090380113836,0),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 6 (-4305441243766195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 6 (-4305441243766195) splitn arean0 arean1
end FifthStrict.CloudFourTree20860
