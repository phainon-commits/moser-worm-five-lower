import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22739
def cn0 : Cut := ⟨22739,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,3537118876014220),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨22739,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨868889708286943,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6662835913079284,[8, 1, 3, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨12988373326943572,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨19047765440768020,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13342062695016782,[0, 9, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12218919855837237,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6928747097996094,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done .done)) (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done))) (.branch (1,0) .done .done)) .done)
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨22739,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨15808591905149640,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9181540874133501,[0, 9, 7, 2, 8, 10, 1, 3, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨1931908195404399,[0, 9, 7, 2, 8, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨45135553063240394,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨22739,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 5 (4079545190056917) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 5 (4079545190056917) splitn10 arean100 arean101
def cn11 : Cut := ⟨22739,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨17028252377749134,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨8544906274745791,[0, 9, 2, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16028641473908900,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22440280729473529,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨585939785269864,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7429573396780714,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done .done)) (.branch (1,0) .done .done))) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨22739,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 3 (12238635570170752) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 3 (12238635570170752) splitn1 arean10 arean11
def cn : Cut := ⟨22739,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree22739
