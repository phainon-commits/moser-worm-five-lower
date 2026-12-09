import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0220
def c36694 : Cut := ⟨36694,[(62489100142917890,63668139768255964),(312150740808254927,313035020527258482),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def f36694 : AnnotatedLeaf := [⟨⟨20181084714908416,[5, 12, 0, 9, 6, 7, 10, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2276764868257792,[12, 0, 9, 6, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6285750885168896,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3321781545156864,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨6772929750106112,[12, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13539124320830464,[9, 2, 10, 1, 3, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11887619470870528,[12, 0, 9, 2, 7, 10, 1, 3, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7792538482628864,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t36694 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)) .done)
def c22444 : Cut := ⟨22444,[(61310060517579817,62489100142917890),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(8159090380113834,8499052479285243),(-11301783264886261,-11032693187150874),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def f22444 : AnnotatedLeaf := [⟨⟨27520465548860160,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6184866708315904,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨8953226690597632,[3, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨16018878972470016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨814675701471488,[12, 0, 9, 6, 2, 7, 3, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5821757912609024,[12, 0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨946913845008128,[4, 12, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨4104805918877184,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨1692002739718400,[12, 0, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t22444 : CornerProof.Search := (.branch (0,0) (.branch (1,3) (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)) .done) .done)
def c23525 : Cut := ⟨23525,[(61310060517579817,62489100142917890),(312150740808254927,313035020527258482),(4863538454519552,5305678314021330),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2039772595028458,2379734694199868),(-1883630544147711,-1614540466412324)]⟩
def f23525 : AnnotatedLeaf := [⟨⟨27520465548860160,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6184866708315904,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨8953226690597632,[3, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨16018878972470016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨814675701471488,[12, 0, 9, 6, 2, 7, 3, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5821757912609024,[12, 0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨946913845008128,[4, 12, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨4104805918877184,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨1692002739718400,[12, 0, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t23525 : CornerProof.Search := (.branch (0,0) (.branch (1,3) (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))) .done) .done)
def c363 : Cut := ⟨363,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16488161809813373,16658142859399078),(-5919981710178518,-5785436671310825),(4079545190056917,4759469388399736),(-8610882487532389,-8476337448664696),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f363 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t363 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,1) (.branch (0,0) (.branch (2,3) .done .done) .done) .done))) .done))
def c460 : Cut := ⟨460,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-9937728686292642,-8610882487532389),(666305042853673,5439393586742556),(-11301783264886261,-10763603109415486),(0,4772346350670293),(-8610882487532389,-4305441243766195)]⟩
def f460 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 8, 2, 12, 9, 1, 7]⟩,(.rotate 7 .terminal)⟩]
def t460 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (2,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)) .done)))
def c493 : Cut := ⟨493,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-17678029156913310),(-11615282798115193,-10763603109415486),(-17678029156913310,-16318180760227671),(-15845318652024457,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-1396029415372008)]⟩
def f493 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 7, 8, 2, 1, 12, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t493 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (2,1) (.branch (0,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done)) .done)) .done))
def c494 : Cut := ⟨494,[(66026219018932111,75458536021636699),(155633230544625685,162707468296654125),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-16546837520508525,-12916323731298583),(-8159090380113836,-5439393586742557),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f494 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t494 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) (.branch (1,3) .done (.branch (2,1) (.branch (1,1) (.branch (0,0) .done .done) .done) .done)) .done)))
def c509 : Cut := ⟨509,[(12969435878718806,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,3934093874043614)]⟩
def f509 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t509 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))) .done) .done)
def cuts : List Cut := [c36694,c22444,c23525,c363,c460,c493,c494,c509]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f36694,t36694,c36694.box),(f22444,t22444,c22444.box),(f23525,t23525,c23525.box),(f363,t363,c363.box),(f460,t460,c460.box),(f493,t493,c493.box),(f494,t494,c494.box),(f509,t509,c509.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check36694 : FifthStrict.CornerKernel.rawCheck f36694 t36694 c36694.box = true := check_of_batch batchCheckOK 0 rfl
theorem area36694 : StrictCut c36694 := physical c36694 f36694 t36694 check36694
theorem check22444 : FifthStrict.CornerKernel.rawCheck f22444 t22444 c22444.box = true := check_of_batch batchCheckOK 1 rfl
theorem area22444 : StrictCut c22444 := physical c22444 f22444 t22444 check22444
theorem check23525 : FifthStrict.CornerKernel.rawCheck f23525 t23525 c23525.box = true := check_of_batch batchCheckOK 2 rfl
theorem area23525 : StrictCut c23525 := physical c23525 f23525 t23525 check23525
theorem check363 : FifthStrict.CornerKernel.rawCheck f363 t363 c363.box = true := check_of_batch batchCheckOK 3 rfl
theorem area363 : StrictCut c363 := physical c363 f363 t363 check363
theorem check460 : FifthStrict.CornerKernel.rawCheck f460 t460 c460.box = true := check_of_batch batchCheckOK 4 rfl
theorem area460 : StrictCut c460 := physical c460 f460 t460 check460
theorem check493 : FifthStrict.CornerKernel.rawCheck f493 t493 c493.box = true := check_of_batch batchCheckOK 5 rfl
theorem area493 : StrictCut c493 := physical c493 f493 t493 check493
theorem check494 : FifthStrict.CornerKernel.rawCheck f494 t494 c494.box = true := check_of_batch batchCheckOK 6 rfl
theorem area494 : StrictCut c494 := physical c494 f494 t494 check494
theorem check509 : FifthStrict.CornerKernel.rawCheck f509 t509 c509.box = true := check_of_batch batchCheckOK 7 rfl
theorem area509 : StrictCut c509 := physical c509 f509 t509 check509
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area36694
  · exact area22444
  · exact area23525
  · exact area363
  · exact area460
  · exact area493
  · exact area494
  · exact area509
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0220
