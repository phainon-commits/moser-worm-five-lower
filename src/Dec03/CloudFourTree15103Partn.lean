import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15103
def cn00 : Cut := ⟨15103,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨7506548770066969,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43721077336140240,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨20829967931720725,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (1,1) .done .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨15103,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨20603543026631168,[6, 12, 0, 9, 7, 2, 8, 10, 1, 3]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3159249594723584,[12, 0, 9, 7, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20527680248406528,[11, 6, 12, 0, 9, 7, 2, 8, 10, 3]⟩,(.cut 3 8 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨12781784887546624,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6154184744051200,[12, 0, 9, 7, 2, 8, 10, 1, 3, 11, 6]⟩,(.cut 0 6 true (.side 0 true) (.cut 2 6 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1533954050468608,[11, 6, 12, 0, 9, 7, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7297197486100224,[12, 0, 9, 7, 2, 8, 3, 6]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done .done) .done)
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨15103,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (8839014578456653) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (8839014578456653) splitn0 arean00 arean01
def cn1 : Cut := ⟨15103,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4323197099628268,[0, 7, 8, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17391391217561038,[0, 9, 7, 8, 3, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨6484796370018342,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨63202652479389,[0, 9, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨33113455715271589,[0, 9, 7, 8, 10, 3, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨10681550982969308,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (1,3) .done .done) (.branch (0,1) .done .done)) .done))))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15103,[(63668139768255964,66026219018932111),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 3 (16998104958570488) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (16998104958570488) splitn arean0 arean1
end FifthStrict.CloudFourTree15103
