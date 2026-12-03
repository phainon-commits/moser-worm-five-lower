import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22801
def cn0 : Cut := ⟨22801,[(63668139768255964,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10198862975142293),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨980594111140479,[0, 9, 7, 2, 10, 3, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨7107557945543618,[0, 9, 7, 8, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10918147409249232,[0, 9, 2, 10, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨53051294571994605,[8, 3, 6, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨22801,[(63668139768255964,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(10198862975142293,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨34564998805493575,[0, 9, 2, 8, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36839921901105594,[0, 9, 2, 8, 10, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨652673331328766,[0, 9, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨22801,[(63668139768255964,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 5 (10198862975142293) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (10198862975142293) splitn arean0 arean1
end FifthStrict.CloudFourTree22801
