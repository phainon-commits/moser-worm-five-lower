import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14847
def cn000 : Cut := ⟨14847,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨14847,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨21706632377776128,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20756302886206208,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13689944586943744,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7418190715984640,[12, 0, 9, 2, 10, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2954541532135680,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2879920220870400,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2652061718011136,[0, 7, 3, 5, 12]⟩,.terminal⟩]
def tn001 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨14847,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
theorem splitn00 : WormCoverage.split cn00.box 4 (-6996342021120067) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 4 (-6996342021120067) splitn00 arean000 arean001
def cn01 : Cut := ⟨14847,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨21706632377776128,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20756302886206208,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13689944586943744,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7418190715984640,[12, 0, 9, 2, 10, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2954541532135680,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2879920220870400,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2652061718011136,[0, 7, 3, 5, 12]⟩,.terminal⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨14847,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (3399620991714097) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (3399620991714097) splitn0 arean00 arean01
def cn1 : Cut := ⟨14847,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨21706632377776128,[12, 0, 9, 6, 2, 7, 10, 3, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20756302886206208,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13689944586943744,[12, 0, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7418190715984640,[12, 0, 9, 2, 10, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2954541532135680,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2879920220870400,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨2652061718011136,[0, 7, 3, 5, 12]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (1,3) .done (.branch (2,1) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)) .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14847,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 5 (8839014578456653) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (8839014578456653) splitn arean0 arean1
end FifthStrict.CloudFourTree14847
