import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23263
def cn0 : Cut := ⟨23263,[(66026219018932111,70742377520284405),(153864671106618575,155633230544625685),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-12262625885097785,-10436754186315087),(-16318180760227671,-13598483966856393),(-12916323731298583,-9726297293866553),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨23443514747105280,[6, 4, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14453854604528896,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨33684555492773632,[6, 4, 0, 8, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨475669193520128,[4, 0, 2, 1, 6]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨23263,[(66026219018932111,70742377520284405),(153864671106618575,155633230544625685),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10436754186315087,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9726297293866553),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨23716325809208576,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨45286714127256832,[6, 4, 0, 8, 5, 1]⟩,.terminal⟩,⟨⟨3054554101462528,[4, 0, 2, 1, 6]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨23263,[(66026219018932111,70742377520284405),(153864671106618575,155633230544625685),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-12262625885097785,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-9726297293866553),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 4 (-10436754186315087) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 4 (-10436754186315087) splitn arean0 arean1
end FifthStrict.CloudFourTree23263
