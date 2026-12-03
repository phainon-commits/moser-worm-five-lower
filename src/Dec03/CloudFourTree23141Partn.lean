import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23141
def cn000 : Cut := ⟨23141,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨23646593754258198,[0, 9, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17284214462358936,[0, 2, 8, 3, 4, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16001647574696828,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7739060504494483,[0, 9, 7, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5371114840879213,[12, 0, 9, 7, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2014962901240278,[0, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨23141,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16658142859399078,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨15267519336798464,[6, 12, 0, 7, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17822539468640256,[12, 0, 9, 2, 8, 10, 3, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨625526286979840,[1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10463057641444352,[4, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13946010595890688,[12, 0, 9, 7, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9498595730707456,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4434344977466880,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨23141,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8341792409797002),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn00 : WormCoverage.split cn00.box 3 (16658142859399078) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 3 (16658142859399078) splitn00 arean000 arean001
def cn01 : Cut := ⟨23141,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-8341792409797002,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨15267519336798464,[6, 12, 0, 7, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17822539468640256,[12, 0, 9, 2, 8, 10, 3, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨625526286979840,[1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10463057641444352,[4, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13946010595890688,[12, 0, 9, 7, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9498595730707456,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4434344977466880,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨23141,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (-8341792409797002) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (-8341792409797002) splitn0 arean00 arean01
def cn1 : Cut := ⟨23141,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨15267519336798464,[6, 12, 0, 7, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17822539468640256,[12, 0, 9, 2, 8, 10, 3, 11, 6]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨625526286979840,[1, 3, 6, 12, 0, 9, 7, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10463057641444352,[4, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13946010595890688,[12, 0, 9, 7, 8, 1, 3, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9498595730707456,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4434344977466880,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨23141,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-1614540466412324) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-1614540466412324) splitn arean0 arean1
end FifthStrict.CloudFourTree23141
