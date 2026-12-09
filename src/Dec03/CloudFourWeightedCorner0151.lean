import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0151
def c10768 : Cut := ⟨10768,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10768 : AnnotatedLeaf := [⟨⟨24324208849044335,[5, 9, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨5549264051770233,[9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨7975054132019462,[9, 2, 7, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29876889727808659,[9, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4332177277285244,[2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t10768 : CornerProof.Search := (.branch (1,0) .done .done)
def c10916 : Cut := ⟨10916,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10916 : AnnotatedLeaf := [⟨⟨14731478015889643,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32452316697507276,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10448854025448341,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨196685598439760,[4, 0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14228259700642913,[4, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10916 : CornerProof.Search := (.branch (0,0) .done .done)
def c10917 : Cut := ⟨10917,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f10917 : AnnotatedLeaf := [⟨⟨14731478015889643,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨32452316697507276,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10448854025448341,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨196685598439760,[4, 0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14228259700642913,[4, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t10917 : CornerProof.Search := (.branch (0,0) .done .done)
def c10947 : Cut := ⟨10947,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-19717801751941769,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f10947 : AnnotatedLeaf := [⟨⟨14731478015889643,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32452316697507276,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10448854025448341,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨196685598439760,[4, 0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14228259700642913,[4, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10947 : CornerProof.Search := (.branch (2,3) .done .done)
def c11193 : Cut := ⟨11193,[(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,10878787173485113),(9149062643003162,9687242798473936),(0,5439393586742556),(0,4305441243766194)]⟩
def f11193 : AnnotatedLeaf := [⟨⟨22831452922315514,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4909210599230893,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15648576344258187,[0, 9, 8, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13355771868455280,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15312582303668059,[0, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t11193 : CornerProof.Search := (.branch (1,0) .done .done)
def c11300 : Cut := ⟨11300,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11300 : AnnotatedLeaf := [⟨⟨14812013819572466,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1695958196104631,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨344766908204291,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨32218693479453852,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22986161634592694,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11300 : CornerProof.Search := (.branch (2,0) .done .done)
def c11323 : Cut := ⟨11323,[(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11323 : AnnotatedLeaf := [⟨⟨4412966085579782,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18120860992478776,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5135529229564876,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26346785719585587,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18041452010718913,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t11323 : CornerProof.Search := (.branch (1,0) .done .done)
def c11475 : Cut := ⟨11475,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11475 : AnnotatedLeaf := [⟨⟨9420619612470438,[4, 0, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6594222239690805,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 2 true (.side 6 true) .terminal (.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨21435796404992652,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23472396574371599,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11134559206402440,[4, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t11475 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c10768,c10916,c10917,c10947,c11193,c11300,c11323,c11475]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10768,t10768,c10768.box),(f10916,t10916,c10916.box),(f10917,t10917,c10917.box),(f10947,t10947,c10947.box),(f11193,t11193,c11193.box),(f11300,t11300,c11300.box),(f11323,t11323,c11323.box),(f11475,t11475,c11475.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10768 : FifthStrict.CornerKernel.rawCheck f10768 t10768 c10768.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10768 : StrictCut c10768 := physical c10768 f10768 t10768 check10768
theorem check10916 : FifthStrict.CornerKernel.rawCheck f10916 t10916 c10916.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10916 : StrictCut c10916 := physical c10916 f10916 t10916 check10916
theorem check10917 : FifthStrict.CornerKernel.rawCheck f10917 t10917 c10917.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10917 : StrictCut c10917 := physical c10917 f10917 t10917 check10917
theorem check10947 : FifthStrict.CornerKernel.rawCheck f10947 t10947 c10947.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10947 : StrictCut c10947 := physical c10947 f10947 t10947 check10947
theorem check11193 : FifthStrict.CornerKernel.rawCheck f11193 t11193 c11193.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11193 : StrictCut c11193 := physical c11193 f11193 t11193 check11193
theorem check11300 : FifthStrict.CornerKernel.rawCheck f11300 t11300 c11300.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11300 : StrictCut c11300 := physical c11300 f11300 t11300 check11300
theorem check11323 : FifthStrict.CornerKernel.rawCheck f11323 t11323 c11323.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11323 : StrictCut c11323 := physical c11323 f11323 t11323 check11323
theorem check11475 : FifthStrict.CornerKernel.rawCheck f11475 t11475 c11475.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11475 : StrictCut c11475 := physical c11475 f11475 t11475 check11475
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10768
  · exact area10916
  · exact area10917
  · exact area10947
  · exact area11193
  · exact area11300
  · exact area11323
  · exact area11475
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0151
