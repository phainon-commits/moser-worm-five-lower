import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0821
def c28073 : Cut := ⟨28073,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(10145526214251397,15804379850547748),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f28073 : AnnotatedLeaf := [⟨⟨26076875554642364,[2, 1, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20926723749591587,[4, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨25053994733693983,[9, 2, 7, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28073 : CornerProof.Search := (.branch (2,1) (.branch (1,0) (.branch (2,0) .done (.branch (1,1) .done (.branch (0,3) .done .done))) .done) .done)
def c28076 : Cut := ⟨28076,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f28076 : AnnotatedLeaf := [⟨⟨26190179085699665,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16221435369781219,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29645979582447050,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t28076 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))) .done)
def c28078 : Cut := ⟨28078,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f28078 : AnnotatedLeaf := [⟨⟨25611131800447119,[5, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15697933114345255,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30748529123135561,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28078 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) (.branch (0,0) (.branch (2,3) .done .done) .done) .done)))
def c28295 : Cut := ⟨28295,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]⟩
def f28295 : AnnotatedLeaf := [⟨⟨17497484351451653,[0, 2, 12, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨21062003040240454,[0, 7, 12, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨33498106646235828,[0, 11, 7, 1, 5, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t28295 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done) .done)
def c28296 : Cut := ⟨28296,[(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1408958709470233),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f28296 : AnnotatedLeaf := [⟨⟨3763735962501226,[2, 7, 12, 1, 9, 10, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨32245562451640564,[0, 2, 7, 12, 1, 9, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36048295623786144,[0, 6, 2, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28296 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) (.branch (0,3) .done (.branch (1,1) .done .done)) .done)) .done)
def c28363 : Cut := ⟨28363,[(61310060517579817,66026219018932111),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-16318180760227671,-10878787173485114),(-12352377221351726,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f28363 : AnnotatedLeaf := [⟨⟨7079368078007258,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21288200258664012,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨43690025701256664,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t28363 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) (.branch (2,1) .done .done))) .done)
def c28383 : Cut := ⟨28383,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]⟩
def f28383 : AnnotatedLeaf := [⟨⟨16451185964339569,[9, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨33112985467412897,[4, 9, 2, 1]⟩,.terminal⟩,⟨⟨22493422606175468,[9, 2, 1, 3, 4]⟩,.terminal⟩]
def t28383 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done))
def c28524 : Cut := ⟨28524,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-2152720621883098,-1076360310941549)]⟩
def f28524 : AnnotatedLeaf := [⟨⟨5972095341481719,[0, 9, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36773950398801347,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨29311548297644868,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t28524 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) .done))
def cuts : List Cut := [c28073,c28076,c28078,c28295,c28296,c28363,c28383,c28524]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28073,t28073,c28073.box),(f28076,t28076,c28076.box),(f28078,t28078,c28078.box),(f28295,t28295,c28295.box),(f28296,t28296,c28296.box),(f28363,t28363,c28363.box),(f28383,t28383,c28383.box),(f28524,t28524,c28524.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28073 : FifthStrict.CornerKernel.rawCheck f28073 t28073 c28073.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28073 : StrictCut c28073 := physical c28073 f28073 t28073 check28073
theorem check28076 : FifthStrict.CornerKernel.rawCheck f28076 t28076 c28076.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28076 : StrictCut c28076 := physical c28076 f28076 t28076 check28076
theorem check28078 : FifthStrict.CornerKernel.rawCheck f28078 t28078 c28078.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28078 : StrictCut c28078 := physical c28078 f28078 t28078 check28078
theorem check28295 : FifthStrict.CornerKernel.rawCheck f28295 t28295 c28295.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28295 : StrictCut c28295 := physical c28295 f28295 t28295 check28295
theorem check28296 : FifthStrict.CornerKernel.rawCheck f28296 t28296 c28296.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28296 : StrictCut c28296 := physical c28296 f28296 t28296 check28296
theorem check28363 : FifthStrict.CornerKernel.rawCheck f28363 t28363 c28363.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28363 : StrictCut c28363 := physical c28363 f28363 t28363 check28363
theorem check28383 : FifthStrict.CornerKernel.rawCheck f28383 t28383 c28383.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28383 : StrictCut c28383 := physical c28383 f28383 t28383 check28383
theorem check28524 : FifthStrict.CornerKernel.rawCheck f28524 t28524 c28524.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28524 : StrictCut c28524 := physical c28524 f28524 t28524 check28524
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28073
  · exact area28076
  · exact area28078
  · exact area28295
  · exact area28296
  · exact area28363
  · exact area28383
  · exact area28524
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0821
