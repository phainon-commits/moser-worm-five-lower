import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23538
def cn0 : Cut := ⟨23538,[(62489100142917890,63078619955586927),(312150740808254927,313035020527258482),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨27520465548860160,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6184866708315904,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨8953226690597632,[3, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨16018878972470016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨814675701471488,[12, 0, 9, 6, 2, 7, 3, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5821757912609024,[12, 0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨946913845008128,[4, 12, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨4104805918877184,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨1692002739718400,[12, 0, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,0) (.branch (1,3) (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)) .done)) .done) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn100 : Cut := ⟨23538,[(63078619955586927,63668139768255964),(312150740808254927,312592880667756704),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨22604372232247434,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨21029539675341696,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12759633897747478,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9644859223650070,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨5369961167120963,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨617972593499603,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨31255248320692,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨23538,[(63078619955586927,63668139768255964),(312592880667756704,313035020527258482),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨27520465548860160,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6184866708315904,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨8953226690597632,[3, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨16018878972470016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨814675701471488,[12, 0, 9, 6, 2, 7, 3, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5821757912609024,[12, 0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨946913845008128,[4, 12, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨4104805918877184,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨1692002739718400,[12, 0, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨23538,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
theorem splitn10 : WormCoverage.split cn10.box 1 (312592880667756704) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 1 (312592880667756704) splitn10 arean100 arean101
def cn11 : Cut := ⟨23538,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(4863538454519552,5305678314021330),(16488161809813373,16658142859399078),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨27520465548860160,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6184866708315904,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨8953226690597632,[3, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨16018878972470016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨814675701471488,[12, 0, 9, 6, 2, 7, 3, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5821757912609024,[12, 0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨946913845008128,[4, 12, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨4104805918877184,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨1692002739718400,[12, 0, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨23538,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
theorem splitn1 : WormCoverage.split cn1.box 3 (16488161809813373) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 3 (16488161809813373) splitn1 arean10 arean11
def cn : Cut := ⟨23538,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 0 (63078619955586927) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (63078619955586927) splitn arean0 arean1
end FifthStrict.CloudFourTree23538
