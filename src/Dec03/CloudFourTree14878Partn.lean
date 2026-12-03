import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14878
def cn0 : Cut := ⟨14878,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8499052479285243,8839014578456653),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2690900777353873,-2421810699618486)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨12343372482124800,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24388198725898752,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9312560544242432,[9, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10684834374925056,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨7359812416037632,[12, 0, 9, 6, 7, 10, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7968815494699264,[12, 0, 9, 6, 2, 10, 3, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14878,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8499052479285243,8839014578456653),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨16032219637859620,[0, 9, 2, 7, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28111194723012516,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11234564277464948,[0, 9, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13196207401298712,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3483407998292138,[0, 9, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14878,[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(6189958033024885,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(8499052479285243,8839014578456653),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-2421810699618486) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-2421810699618486) splitn arean0 arean1
end FifthStrict.CloudFourTree14878
