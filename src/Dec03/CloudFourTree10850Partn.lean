import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree10850
def cn0 : Cut := ⟨10850,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-12916323731298583,-8610882487532389)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 7, 9, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨10850,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-12916323731298583,-8610882487532389)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 7, 9, 1, 3, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))) .done) .done) .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨10850,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-12916323731298583,-8610882487532389)]⟩
theorem splitn : WormCoverage.split cn.box 3 (13598483966856391) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (13598483966856391) splitn arean0 arean1
end FifthStrict.CloudFourTree10850
