import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23245
def cn0 : Cut := ⟨23245,[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨23245,[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26253843753707008,[10, 1, 11, 6, 12, 0, 9, 7, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11669456148554752,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5072247623929344,[12, 0, 9, 7, 2, 8, 10, 1, 6]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2250129177180928,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨12847225007850496,[10, 1, 3, 6, 12, 0, 9, 7, 2, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨676283937131776,[10, 1, 11, 6, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13288408389573632,[3, 6, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 7 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨23245,[(63668139768255964,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 2 (5305678314021330) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (5305678314021330) splitn arean0 arean1
end FifthStrict.CloudFourTree23245
