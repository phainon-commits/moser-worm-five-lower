import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15024
def cn0 : Cut := ⟨15024,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨37697450686525998,[0, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12253563357864386,[0, 7, 8, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1837909354050207,[2, 10, 1, 6, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨20268670639487343,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15024,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(7479166181771014,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨3065225062458941,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨7151615832035852,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨7979448924679835,[2, 10, 1, 6, 12, 0]⟩,(.rotate 3 .terminal)⟩,⟨⟨6938798700018821,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14151422094046885,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14272072519257824,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18499010905429774,[0, 9, 7, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) (.branch (0,1) .done (.branch (1,1) .done (.branch (0,0) .done .done)))))) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15024,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 5 (7479166181771014) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (7479166181771014) splitn arean0 arean1
end FifthStrict.CloudFourTree15024
