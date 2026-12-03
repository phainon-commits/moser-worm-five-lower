import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23144
def cn0 : Cut := ⟨23144,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨29428866314479616,[6, 12, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28119555599135488,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1428451187868416,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨342637163832832,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨574918608609280,[12, 0, 7, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1672541141355520,[1, 6, 12, 0, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10490624022646784,[0, 2, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨23144,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨39260532830508827,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18849170599917856,[0, 7, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10578888207921082,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2144804059205238,[0, 9, 7, 8, 1, 3, 11, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1224198340374933,[0, 9, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def tn100 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23144,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8341792409797002,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨29428866314479616,[6, 12, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28119555599135488,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1428451187868416,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨342637163832832,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨574918608609280,[12, 0, 7, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1672541141355520,[1, 6, 12, 0, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10490624022646784,[0, 2, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23144,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn10 : WormCoverage.split cn10.box 6 (-8341792409797002) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 6 (-8341792409797002) splitn10 arean100 arean101
def cn11 : Cut := ⟨23144,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨29428866314479616,[6, 12, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28119555599135488,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1428451187868416,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨342637163832832,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨574918608609280,[12, 0, 7, 2, 8, 10, 1, 3, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1672541141355520,[1, 6, 12, 0, 7, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10490624022646784,[0, 2, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨23144,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-8072702332061615) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-8072702332061615) splitn1 arean10 arean11
def cn : Cut := ⟨23144,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 2 (5305678314021330) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (5305678314021330) splitn arean0 arean1
end FifthStrict.CloudFourTree23144
