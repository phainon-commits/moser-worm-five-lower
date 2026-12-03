import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35443
def cn0 : Cut := ⟨35443,[(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(7479166181771014,7819128280942424),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨32520808377389049,[9, 2, 1, 3, 7, 12]⟩,.terminal⟩,⟨⟨13941689243227459,[0, 2, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25595096417311426,[9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35443,[(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(7479166181771014,7819128280942424),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨10374262670231257,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨10652528345818652,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8860061827055997,[0, 9, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11681911573018302,[0, 8, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30488829621803725,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35443,[(56593902016227524,61310060517579817),(81353734148327062,84890853024341283),(0,7074237752028440),(7479166181771014,7819128280942424),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree35443
