import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree23722
def cn0 : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16488161809813373),(-7265432098855454,-6996342021120067),(8499052479285243,8669033528870948),(-11570873342621648,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨20181084714908416,[5, 12, 0, 9, 6, 7, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2276764868257792,[12, 0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6285750885168896,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3321781545156864,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨6772929750106112,[12, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13539124320830464,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11887619470870528,[12, 0, 9, 2, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7792538482628864,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-7265432098855454,-7130887059987761),(8499052479285243,8669033528870948),(-11570873342621648,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨20181084714908416,[5, 12, 0, 9, 6, 7, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2276764868257792,[12, 0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6285750885168896,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3321781545156864,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨6772929750106112,[12, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13539124320830464,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11887619470870528,[12, 0, 9, 2, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7792538482628864,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-7130887059987761,-6996342021120067),(8499052479285243,8669033528870948),(-11570873342621648,-11436328303753955),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨19357046242796544,[5, 12, 0, 9, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨9163469251250176,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨43537078543881216,[5, 12, 0, 9, 6, 7, 1, 3]⟩,.terminal⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn1110 : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-7130887059987761,-6996342021120067),(8499052479285243,8669033528870948),(-11436328303753955,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-2018175583015405)]⟩
def fn1110 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn1110 : CornerProof.Search := .done
theorem checkn1110 : CornerKernel.rawCheck fn1110 tn1110 cn1110.box = true := by decide +kernel
theorem arean1110 : StrictCut cn1110 := physical cn1110 fn1110 tn1110 checkn1110
def cn1111 : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-7130887059987761,-6996342021120067),(8499052479285243,8669033528870948),(-11436328303753955,-11301783264886261),(2549715743785573,2719696793371278),(-2018175583015405,-1883630544147711)]⟩
def fn1111 : AnnotatedLeaf := [⟨⟨20181084714908416,[5, 12, 0, 9, 6, 7, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2276764868257792,[12, 0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6285750885168896,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3321781545156864,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨6772929750106112,[12, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13539124320830464,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11887619470870528,[12, 0, 9, 2, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7792538482628864,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def tn1111 : CornerProof.Search := (.branch (2,3) .done .done)
theorem checkn1111 : CornerKernel.rawCheck fn1111 tn1111 cn1111.box = true := by decide +kernel
theorem arean1111 : StrictCut cn1111 := physical cn1111 fn1111 tn1111 checkn1111
def cn111 : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-7130887059987761,-6996342021120067),(8499052479285243,8669033528870948),(-11436328303753955,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn111 : WormCoverage.split cn111.box 8 (-2018175583015405) = some (cn1110.box,cn1111.box) := by decide +kernel
theorem arean111 : StrictCut cn111 :=
  CloudFourSplit.join cn111 cn1110 cn1111 8 (-2018175583015405) splitn111 arean1110 arean1111
def cn11 : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-7130887059987761,-6996342021120067),(8499052479285243,8669033528870948),(-11570873342621648,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn11 : WormCoverage.split cn11.box 6 (-11436328303753955) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 6 (-11436328303753955) splitn11 arean110 arean111
def cn1 : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16488161809813373,16658142859399078),(-7265432098855454,-6996342021120067),(8499052479285243,8669033528870948),(-11570873342621648,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn1 : WormCoverage.split cn1.box 4 (-7130887059987761) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 4 (-7130887059987761) splitn1 arean10 arean11
def cn : Cut := ⟨23722,[(63078619955586927,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,5747818173523107),(16318180760227669,16658142859399078),(-7265432098855454,-6996342021120067),(8499052479285243,8669033528870948),(-11570873342621648,-11301783264886261),(2549715743785573,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
theorem splitn : WormCoverage.split cn.box 3 (16488161809813373) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (16488161809813373) splitn arean0 arean1
end FifthStrict.CloudFourTree23722
