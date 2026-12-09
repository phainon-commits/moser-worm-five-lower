import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0417
def c17613 : Cut := ⟨17613,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f17613 : AnnotatedLeaf := [⟨⟨4684105120730499,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15127190853275424,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14087319067842673,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6841869844096080,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19811295901948329,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11505813250034928,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t17613 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def c17875 : Cut := ⟨17875,[(11790396253380733,14148475504056880),(374934600857507334,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,8610882487532388),(0,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,2152720621883097)]⟩
def f17875 : AnnotatedLeaf := [⟨⟨8375568974656715,[0, 9, 2, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨15148596657575492,[0, 9, 6, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3537340077527169,[0, 9, 2, 3, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36010504334026311,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1005669793577708,[0, 9, 2, 3, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7979914200564538,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t17875 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def c17877 : Cut := ⟨17877,[(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(0,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-5381801554707744),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f17877 : AnnotatedLeaf := [⟨⟨7366754796481219,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨7304212912201700,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4049689310867914,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3800183694808007,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨41342128325610832,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8194624997958261,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t17877 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done .done))
def c17932 : Cut := ⟨17932,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17932 : AnnotatedLeaf := [⟨⟨2977587103380538,[5, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨9382207366413481,[8, 5, 6, 10, 1, 12]⟩,.terminal⟩,⟨⟨15224207699805806,[4, 9, 2, 10, 1, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10026131969077321,[5, 6, 10, 1, 11, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17374456169752650,[4, 0, 5, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17073003729498137,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t17932 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done .done))
def c17936 : Cut := ⟨17936,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17936 : AnnotatedLeaf := [⟨⟨9142362088533531,[5, 6, 10, 1, 7, 4, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨21200108646173655,[0, 5, 6, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16453085779259465,[4, 9, 2, 1, 7]⟩,.terminal⟩,⟨⟨308611434588386,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩,⟨⟨14774605509502265,[5, 6, 10, 1, 7, 12, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨10178820579870630,[0, 5, 10, 1, 11, 7, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t17936 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c18256 : Cut := ⟨18256,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f18256 : AnnotatedLeaf := [⟨⟨8957531396322529,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10473825728777373,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1933903974586467,[4, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨29509354420983467,[4, 12, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 4 true (.side 7 true) .terminal .terminal))⟩,⟨⟨20653889940484683,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨529088576773414,[4, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t18256 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done .done))
def c18346 : Cut := ⟨18346,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f18346 : AnnotatedLeaf := [⟨⟨7054215358947788,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨3617052850565852,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2068759039183750,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5662365069249047,[2, 7, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44304616982177333,[2, 7, 10, 1, 11, 3, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 6 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9350584737804164,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t18346 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done .done) .done)
def c18347 : Cut := ⟨18347,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f18347 : AnnotatedLeaf := [⟨⟨3656946608030227,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3948566357524321,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12472777186838566,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5915629581529443,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24354443591338747,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21709230712666629,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18347 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done .done) .done)
def cuts : List Cut := [c17613,c17875,c17877,c17932,c17936,c18256,c18346,c18347]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17613,t17613,c17613.box),(f17875,t17875,c17875.box),(f17877,t17877,c17877.box),(f17932,t17932,c17932.box),(f17936,t17936,c17936.box),(f18256,t18256,c18256.box),(f18346,t18346,c18346.box),(f18347,t18347,c18347.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17613 : FifthStrict.CornerKernel.rawCheck f17613 t17613 c17613.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17613 : StrictCut c17613 := physical c17613 f17613 t17613 check17613
theorem check17875 : FifthStrict.CornerKernel.rawCheck f17875 t17875 c17875.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17875 : StrictCut c17875 := physical c17875 f17875 t17875 check17875
theorem check17877 : FifthStrict.CornerKernel.rawCheck f17877 t17877 c17877.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17877 : StrictCut c17877 := physical c17877 f17877 t17877 check17877
theorem check17932 : FifthStrict.CornerKernel.rawCheck f17932 t17932 c17932.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17932 : StrictCut c17932 := physical c17932 f17932 t17932 check17932
theorem check17936 : FifthStrict.CornerKernel.rawCheck f17936 t17936 c17936.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17936 : StrictCut c17936 := physical c17936 f17936 t17936 check17936
theorem check18256 : FifthStrict.CornerKernel.rawCheck f18256 t18256 c18256.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18256 : StrictCut c18256 := physical c18256 f18256 t18256 check18256
theorem check18346 : FifthStrict.CornerKernel.rawCheck f18346 t18346 c18346.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18346 : StrictCut c18346 := physical c18346 f18346 t18346 check18346
theorem check18347 : FifthStrict.CornerKernel.rawCheck f18347 t18347 c18347.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18347 : StrictCut c18347 := physical c18347 f18347 t18347 check18347
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17613
  · exact area17875
  · exact area17877
  · exact area17932
  · exact area17936
  · exact area18256
  · exact area18346
  · exact area18347
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0417
