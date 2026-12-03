import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree32717
def cn0 : Cut := ⟨32717,[(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-5381801554707744,-4305441243766195)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨41813404847799370,[0, 9, 2, 8, 10, 1, 3, 5, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨30244189190128565,[0, 9, 7, 2, 8, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨32717,[(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-5381801554707744,-4305441243766195)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨41813404847799370,[0, 9, 2, 8, 10, 1, 3, 5, 6, 4]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 6 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30244189190128565,[0, 9, 7, 2, 8, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨32717,[(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-5381801554707744,-4305441243766195)]⟩
theorem splitn : WormCoverage.split cn.box 5 (13598483966856391) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (13598483966856391) splitn arean0 arean1
end FifthStrict.CloudFourTree32717
