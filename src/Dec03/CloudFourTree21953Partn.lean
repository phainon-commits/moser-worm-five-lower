import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21953
def cn0 : Cut := ⟨21953,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨18486778245663929,[0, 9, 7, 2, 1, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28826196158922036,[0, 7, 2, 1, 4, 5, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3804446477951840,[0, 7, 2, 1, 5, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20940173155390129,[0, 7, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨21953,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨6459833673888565,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22598619127423469,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2759892825168643,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24394301720723225,[7, 10, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15844946690724032,[0, 9, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21953,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨9498860900998324,[0, 2, 10, 3, 5]⟩,.terminal⟩,⟨⟨15862544380167192,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨13678715125843635,[0, 7, 10, 3, 4]⟩,.terminal⟩,⟨⟨6536953025677281,[0, 7, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26480520605241500,[0, 7, 10, 11, 5]⟩,.terminal⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21953,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (2719696793371278) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (2719696793371278) splitn1 arean10 arean11
def cn : Cut := ⟨21953,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (2719696793371278) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (2719696793371278) splitn arean0 arean1
end FifthStrict.CloudFourTree21953
