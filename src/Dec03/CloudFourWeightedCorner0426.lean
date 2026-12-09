import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0426
def c29587 : Cut := ⟨29587,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f29587 : AnnotatedLeaf := [⟨⟨7899207037010286,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨16635027097104314,[2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8644659133094356,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7846072703862306,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1967330557679270,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29065297509177400,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29587 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c29640 : Cut := ⟨29640,[(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-19037877553598949,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f29640 : AnnotatedLeaf := [⟨⟨44618278401067,[5, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18250311541540052,[4, 9, 2, 7, 1, 11, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11450592068464964,[9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13202404773535330,[4, 9, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28847791848681399,[4, 0, 6, 2, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨261875527305121,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t29640 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) .done .done))
def c29735 : Cut := ⟨29735,[(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(0,7074237752028440),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f29735 : AnnotatedLeaf := [⟨⟨9252140238640884,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7187856478381288,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6451782174503549,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9620191405781794,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11560797457189729,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27984826283430690,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29735 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c29887 : Cut := ⟨29887,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-5439393586742557),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f29887 : AnnotatedLeaf := [⟨⟨15840367935026080,[2, 12, 1, 3, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12575801015038358,[2, 7, 1, 5, 11, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨738400755358847,[2, 7, 12, 1, 3, 10, 11, 0, 6]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨18001544875857498,[2, 7, 12, 1, 8, 10, 11, 0, 6]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨9186601046617221,[2, 12, 1, 5, 11, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15714878410029930,[2, 7, 12, 1, 4, 11, 0, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t29887 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c29914 : Cut := ⟨29914,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]⟩
def f29914 : AnnotatedLeaf := [⟨⟨26939823419801815,[4, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7832354227148105,[9, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9646021315055817,[4, 9, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18161379283957540,[2, 7, 1, 11, 5, 12, 9]⟩,(.cut 1 6 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7655654883278674,[4, 9, 6, 2, 1, 11, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1822360908685982,[0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29914 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done .done))
def c29983 : Cut := ⟨29983,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12578597669342164,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-1076360310941549)]⟩
def f29983 : AnnotatedLeaf := [⟨⟨13270971118355498,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5005350422662399,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨662495358519383,[6, 2, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22391369836031524,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨10172160296447044,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20555247005912085,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29983 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c29987 : Cut := ⟨29987,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-3399620991714099,0),(-3229080932824647,-1076360310941549)]⟩
def f29987 : AnnotatedLeaf := [⟨⟨1058175063876602,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨10161577835956879,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨694578569256711,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨310862441459926,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11773588144069748,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨48058811983308066,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t29987 : CornerProof.Search := (.branch (2,3) (.branch (0,1) .done .done) .done)
def c30036 : Cut := ⟨30036,[(70742377520284405,71921417145622478),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f30036 : AnnotatedLeaf := [⟨⟨6248842487553297,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2638086238499452,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10147425158174503,[6, 2, 7, 10, 1, 11, 12, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25613876885717002,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19998439097134570,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7410924170849109,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩]
def t30036 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c29587,c29640,c29735,c29887,c29914,c29983,c29987,c30036]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29587,t29587,c29587.box),(f29640,t29640,c29640.box),(f29735,t29735,c29735.box),(f29887,t29887,c29887.box),(f29914,t29914,c29914.box),(f29983,t29983,c29983.box),(f29987,t29987,c29987.box),(f30036,t30036,c30036.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29587 : FifthStrict.CornerKernel.rawCheck f29587 t29587 c29587.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29587 : StrictCut c29587 := physical c29587 f29587 t29587 check29587
theorem check29640 : FifthStrict.CornerKernel.rawCheck f29640 t29640 c29640.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29640 : StrictCut c29640 := physical c29640 f29640 t29640 check29640
theorem check29735 : FifthStrict.CornerKernel.rawCheck f29735 t29735 c29735.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29735 : StrictCut c29735 := physical c29735 f29735 t29735 check29735
theorem check29887 : FifthStrict.CornerKernel.rawCheck f29887 t29887 c29887.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29887 : StrictCut c29887 := physical c29887 f29887 t29887 check29887
theorem check29914 : FifthStrict.CornerKernel.rawCheck f29914 t29914 c29914.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29914 : StrictCut c29914 := physical c29914 f29914 t29914 check29914
theorem check29983 : FifthStrict.CornerKernel.rawCheck f29983 t29983 c29983.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29983 : StrictCut c29983 := physical c29983 f29983 t29983 check29983
theorem check29987 : FifthStrict.CornerKernel.rawCheck f29987 t29987 c29987.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29987 : StrictCut c29987 := physical c29987 f29987 t29987 check29987
theorem check30036 : FifthStrict.CornerKernel.rawCheck f30036 t30036 c30036.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30036 : StrictCut c30036 := physical c30036 f30036 t30036 check30036
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29587
  · exact area29640
  · exact area29735
  · exact area29887
  · exact area29914
  · exact area29983
  · exact area29987
  · exact area30036
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0426
