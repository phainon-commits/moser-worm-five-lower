import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23242
def cn0 : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,15638256561884849),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(15638256561884849,15978218661056259),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8879972565267777),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨27007967407849216,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16912006950005760,[6, 12, 0, 9, 7, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨576582825212672,[1, 4, 12, 0, 9, 2, 8]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨938433667698176,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4859069880207104,[4, 12, 0, 9, 2, 8, 10, 1]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10202673974674176,[12, 0, 9, 2, 8, 10, 3, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11560859332280832,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8879972565267777),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨54064389412894737,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7830787839666870,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6387272415009442,[12, 0, 7, 2, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2116251011086374,[0, 9, 7, 2, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1658893359270513,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8879972565267777),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn10 : WormCoverage.split cn10.box 3 (15978218661056259) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 3 (15978218661056259) splitn10 arean100 arean101
def cn110 : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(15638256561884849,15978218661056259),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨46946440243316282,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18186860803293748,[0, 2, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4135685033388285,[0, 9, 7, 2, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2560038317097431,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨228569640832190,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨28743532356853733,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22324166206592588,[0, 9, 7, 2, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18200763079850664,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2550105187003253,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨239027207627698,[3, 6, 12, 0, 9, 7, 8, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-8879972565267777,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn11 : WormCoverage.split cn11.box 3 (15978218661056259) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 3 (15978218661056259) splitn11 arean110 arean111
def cn1 : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-8879972565267777) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-8879972565267777) splitn1 arean10 arean11
def cn : Cut := ⟨23242,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 3 (15638256561884849) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (15638256561884849) splitn arean0 arean1
end FifthStrict.CloudFourTree23242
