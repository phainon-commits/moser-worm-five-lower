import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15021
def cn0 : Cut := ⟨15021,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,8839014578456653),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨12960860656675980,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22107480907529227,[0, 9, 6, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨29533939823550861,[0, 9, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7455312650171865,[2, 10, 1, 11, 5, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨15021,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8839014578456653,9518938776799473),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨48334753513257362,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23722840524670573,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨15021,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 5 (8839014578456653) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (8839014578456653) splitn arean0 arean1
end FifthStrict.CloudFourTree15021
