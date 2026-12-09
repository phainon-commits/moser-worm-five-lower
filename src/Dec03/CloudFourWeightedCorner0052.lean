import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0052
def c17266 : Cut := ⟨17266,[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,5439393586742556),(12916323731298582,17112370738676097),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f17266 : AnnotatedLeaf := [⟨⟨7192825858296519,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39411096968352815,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨25453671211278600,[0, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t17266 : CornerProof.Search := (.branch (1,1) .done .done)
def c17269 : Cut := ⟨17269,[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(12916323731298582,16049251731214958),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f17269 : AnnotatedLeaf := [⟨⟨7192825858296519,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39411096968352815,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25453671211278600,[0, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t17269 : CornerProof.Search := (.branch (1,1) .done .done)
def c17377 : Cut := ⟨17377,[(58362461454234633,58951981266903670),(321877817717294032,325414936593308252),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17377 : AnnotatedLeaf := [⟨⟨36885271924374116,[9, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨17955287863652820,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨17217034249900998,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t17377 : CornerProof.Search := (.branch (0,0) .done .done)
def c17499 : Cut := ⟨17499,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17499 : AnnotatedLeaf := [⟨⟨23491869346526814,[0, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨14033158792811235,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨34532565898589886,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17499 : CornerProof.Search := (.branch (2,0) .done .done)
def c17532 : Cut := ⟨17532,[(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17532 : AnnotatedLeaf := [⟨⟨29829597031804874,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16718666563654525,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25509330442468535,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17532 : CornerProof.Search := (.branch (2,0) .done .done)
def c17580 : Cut := ⟨17580,[(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520686062553049,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17580 : AnnotatedLeaf := [⟨⟨38378210012700665,[0, 9, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11193456633810845,[0, 9, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22485927391416425,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t17580 : CornerProof.Search := (.branch (1,0) .done .done)
def c17609 : Cut := ⟨17609,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19207858603184654,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9342748411745530),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f17609 : AnnotatedLeaf := [⟨⟨28896500577362124,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨5883797995216169,[6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨37277295465349641,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t17609 : CornerProof.Search := (.branch (2,0) .done .done)
def c17734 : Cut := ⟨17734,[(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f17734 : AnnotatedLeaf := [⟨⟨6280328623480079,[0, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14692124769712145,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨51085140644735710,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩]
def t17734 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c17266,c17269,c17377,c17499,c17532,c17580,c17609,c17734]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17266,t17266,c17266.box),(f17269,t17269,c17269.box),(f17377,t17377,c17377.box),(f17499,t17499,c17499.box),(f17532,t17532,c17532.box),(f17580,t17580,c17580.box),(f17609,t17609,c17609.box),(f17734,t17734,c17734.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17266 : FifthStrict.CornerKernel.rawCheck f17266 t17266 c17266.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17266 : StrictCut c17266 := physical c17266 f17266 t17266 check17266
theorem check17269 : FifthStrict.CornerKernel.rawCheck f17269 t17269 c17269.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17269 : StrictCut c17269 := physical c17269 f17269 t17269 check17269
theorem check17377 : FifthStrict.CornerKernel.rawCheck f17377 t17377 c17377.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17377 : StrictCut c17377 := physical c17377 f17377 t17377 check17377
theorem check17499 : FifthStrict.CornerKernel.rawCheck f17499 t17499 c17499.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17499 : StrictCut c17499 := physical c17499 f17499 t17499 check17499
theorem check17532 : FifthStrict.CornerKernel.rawCheck f17532 t17532 c17532.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17532 : StrictCut c17532 := physical c17532 f17532 t17532 check17532
theorem check17580 : FifthStrict.CornerKernel.rawCheck f17580 t17580 c17580.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17580 : StrictCut c17580 := physical c17580 f17580 t17580 check17580
theorem check17609 : FifthStrict.CornerKernel.rawCheck f17609 t17609 c17609.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17609 : StrictCut c17609 := physical c17609 f17609 t17609 check17609
theorem check17734 : FifthStrict.CornerKernel.rawCheck f17734 t17734 c17734.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17734 : StrictCut c17734 := physical c17734 f17734 t17734 check17734
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17266
  · exact area17269
  · exact area17377
  · exact area17499
  · exact area17532
  · exact area17580
  · exact area17609
  · exact area17734
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0052
