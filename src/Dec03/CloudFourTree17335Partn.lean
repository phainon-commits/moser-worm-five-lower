import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17335
def cn0 : Cut := ⟨17335,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,1) .done .done) .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨17335,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨8361502475970886,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20933935315463562,[0, 9, 7, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨37001543302481725,[0, 7, 8, 10, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5760612944011761,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨17335,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (3537118876014220) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (3537118876014220) splitn arean0 arean1
end FifthStrict.CloudFourTree17335
