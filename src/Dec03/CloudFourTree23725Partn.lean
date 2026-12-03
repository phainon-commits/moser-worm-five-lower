import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23725
def cn0 : Cut := ⟨23725,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16488161809813373),(-7265432098855454,-6996342021120067),(8499052479285243,8669033528870948),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨20181084714908416,[5, 12, 0, 9, 6, 7, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2276764868257792,[12, 0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6285750885168896,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3321781545156864,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨6772929750106112,[12, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13539124320830464,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11887619470870528,[12, 0, 9, 2, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7792538482628864,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨23725,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-7265432098855454,-6996342021120067),(8499052479285243,8669033528870948),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,1) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨23725,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8499052479285243,8669033528870948),(-11301783264886261,-11032693187150874),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn : WormCoverage.split cn.box 3 (16488161809813373) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (16488161809813373) splitn arean0 arean1
end FifthStrict.CloudFourTree23725
