import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0983
def c20151 : Cut := ⟨20151,[(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f20151 : AnnotatedLeaf := [⟨⟨29049049573520461,[0, 2, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14589923826763489,[0, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28418620637643985,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t20151 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (2,1) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done) .done)) .done)
def c20288 : Cut := ⟨20288,[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20288 : AnnotatedLeaf := [⟨⟨34513341364846131,[0, 8, 10, 3, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30616793604579138,[0, 7, 8, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6927459068502666,[0, 9, 2, 3, 11, 6, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t20288 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (2,1) (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) .done .done))) .done) .done) .done))
def c21813 : Cut := ⟨21813,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8499052479285246,-8159090380113836),(-4305441243766195,-2152720621883098)]⟩
def f21813 : AnnotatedLeaf := [⟨⟨29047816451913690,[9, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨483923741521570,[9, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨42525853844492675,[9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t21813 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,3) (.branch (0,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done))) .done)
def c21832 : Cut := ⟨21832,[(66026219018932111,75458536021636699),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f21832 : AnnotatedLeaf := [⟨⟨42270637087395005,[0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4702191293287747,[4, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨25084765657245183,[6, 7, 10, 1, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t21832 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,1) .done (.branch (1,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done))) .done)
def c24270 : Cut := ⟨24270,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f24270 : AnnotatedLeaf := [⟨⟨24193497718360323,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15015933063500993,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨32848163256066619,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t24270 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (2,3) (.branch (0,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done) .done))) .done)
def c24587 : Cut := ⟨24587,[(71067360526655314,71190887830720333),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14361341137461124,-14073110761309414),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f24587 : AnnotatedLeaf := [⟨⟨1822200436424059,[6, 2, 7, 10, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨5761990319161183,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨64473403282342692,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t24587 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (0,1) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) .done .done)))) .done) .done) .done)
def c26206 : Cut := ⟨26206,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26206 : AnnotatedLeaf := [⟨⟨37082919959014521,[0, 8, 5, 10, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9351675473604025,[0, 5, 10, 11, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25622998605309388,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t26206 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,1) .done (.branch (2,3) .done .done)) .done) .done))) .done)
def c26317 : Cut := ⟨26317,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f26317 : AnnotatedLeaf := [⟨⟨33037756978949330,[4, 7, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨13642901925146033,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25376935133832572,[4, 7, 12, 0, 2, 8, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t26317 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (2,0) (.branch (0,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)) .done) .done))
def cuts : List Cut := [c20151,c20288,c21813,c21832,c24270,c24587,c26206,c26317]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20151,t20151,c20151.box),(f20288,t20288,c20288.box),(f21813,t21813,c21813.box),(f21832,t21832,c21832.box),(f24270,t24270,c24270.box),(f24587,t24587,c24587.box),(f26206,t26206,c26206.box),(f26317,t26317,c26317.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20151 : FifthStrict.CornerKernel.rawCheck f20151 t20151 c20151.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20151 : StrictCut c20151 := physical c20151 f20151 t20151 check20151
theorem check20288 : FifthStrict.CornerKernel.rawCheck f20288 t20288 c20288.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20288 : StrictCut c20288 := physical c20288 f20288 t20288 check20288
theorem check21813 : FifthStrict.CornerKernel.rawCheck f21813 t21813 c21813.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21813 : StrictCut c21813 := physical c21813 f21813 t21813 check21813
theorem check21832 : FifthStrict.CornerKernel.rawCheck f21832 t21832 c21832.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21832 : StrictCut c21832 := physical c21832 f21832 t21832 check21832
theorem check24270 : FifthStrict.CornerKernel.rawCheck f24270 t24270 c24270.box = true := check_of_batch batchCheckOK 4 rfl
theorem area24270 : StrictCut c24270 := physical c24270 f24270 t24270 check24270
theorem check24587 : FifthStrict.CornerKernel.rawCheck f24587 t24587 c24587.box = true := check_of_batch batchCheckOK 5 rfl
theorem area24587 : StrictCut c24587 := physical c24587 f24587 t24587 check24587
theorem check26206 : FifthStrict.CornerKernel.rawCheck f26206 t26206 c26206.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26206 : StrictCut c26206 := physical c26206 f26206 t26206 check26206
theorem check26317 : FifthStrict.CornerKernel.rawCheck f26317 t26317 c26317.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26317 : StrictCut c26317 := physical c26317 f26317 t26317 check26317
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20151
  · exact area20288
  · exact area21813
  · exact area21832
  · exact area24270
  · exact area24587
  · exact area26206
  · exact area26317
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0983
