import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23158
def cn000 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨21263841635442387,[0, 9, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16769094447954760,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11517398481719678,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11456941260097830,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6972957889496431,[0, 9, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2064972404771718,[0, 9, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1713151584560284,[12, 0, 9, 2, 8, 10, 3, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨299236333884848,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨25521430647413771,[0, 9, 2, 8, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14321746404576590,[0, 7, 2, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10721712521279456,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10501995467067194,[1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5583920722029474,[0, 9, 2, 10, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3533036931352650,[0, 9, 7, 2, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1873751344208801,[0, 9, 2, 3, 4, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (16658142859399078) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (16658142859399078) splitn00 arean000 arean001
def cn01 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8341792409797002,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨15267519336798464,[6, 12, 0, 7, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17822539468640256,[12, 0, 9, 2, 8, 10, 3, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨625526286979840,[1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10463057641444352,[4, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13946010595890688,[12, 0, 9, 7, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9498595730707456,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4434344977466880,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,1) (.branch (0,3) .done .done) .done)) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (-8341792409797002) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (-8341792409797002) splitn0 arean00 arean01
def cn100 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨22584028209757769,[0, 7, 8, 1, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17330133128937648,[0, 2, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11860883345182056,[0, 2, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9308953669054540,[1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3925587532892288,[0, 2, 1, 3, 11, 4, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3000998227966564,[0, 9, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2102828898850215,[0, 9, 8, 1, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1944181025286856,[0, 9, 7, 8, 1, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨26637064379195768,[0, 2, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21517690258446492,[0, 7, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12348836772080098,[0, 9, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3481362008301124,[0, 9, 2, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3298556467197637,[0, 9, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3140720740789481,[1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1633363411917336,[0, 7, 8, 1, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
theorem splitn10 : WormCoverage.split cn10.box 3 (16658142859399078) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 3 (16658142859399078) splitn10 arean100 arean101
def cn11 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8341792409797002,-8072702332061615),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨15267519336798464,[6, 12, 0, 7, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17822539468640256,[12, 0, 9, 2, 8, 10, 3, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨625526286979840,[1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10463057641444352,[4, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13946010595890688,[12, 0, 9, 7, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9498595730707456,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4434344977466880,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-8341792409797002) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-8341792409797002) splitn1 arean10 arean11
def cn : Cut := ⟨23158,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-1614540466412324) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-1614540466412324) splitn arean0 arean1
end FifthStrict.CloudFourTree23158
