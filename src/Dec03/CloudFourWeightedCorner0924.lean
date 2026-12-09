import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0924
def c24682 : Cut := ⟨24682,[(71067360526655314,71331897332953441),(344604553604916212,344857067785495492),(3597886077638097,3886116453789807),(-13935491528299065,-13842846050250301),(-7534522176590841,-7399977137723148),(-14361341137461124,-14278408165199213),(-9106757289762995,-8818526913611285),(-3128784976958787,-2719696793371279),(-2152720621883098,0)]⟩
def f24682 : AnnotatedLeaf := [⟨⟨10534077705372581,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26506999852002400,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨35016516480552954,[0, 6, 2, 10, 1, 11, 5, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t24682 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done)) .done)
def c26413 : Cut := ⟨26413,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(0,2719696793371278),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26413 : AnnotatedLeaf := [⟨⟨8894762098213684,[7, 0, 9, 3, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1745772477250137,[7, 0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨61417059462464114,[7, 0, 9, 2, 5, 10, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t26413 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,3) (.branch (0,3) .done .done) .done))) .done))
def c26987 : Cut := ⟨26987,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-3229080932824647),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-6799241983428197),(-1076360310941549,0)]⟩
def f26987 : AnnotatedLeaf := [⟨⟨24280727639477186,[4, 9, 6, 2, 1, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨19718340616644381,[4, 9, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28058525781806367,[9, 2, 7, 1, 3, 4]⟩,.terminal⟩]
def t26987 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (1,3) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)) .done))
def c27005 : Cut := ⟨27005,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27005 : AnnotatedLeaf := [⟨⟨20484202449033489,[4, 0, 9, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9754492061319307,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨41818899527575138,[2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t27005 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) (.branch (0,1) (.branch (2,1) .done .done) .done))) .done)
def c27042 : Cut := ⟨27042,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f27042 : AnnotatedLeaf := [⟨⟨11544525843649648,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27567908754489801,[4, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32945159439788485,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27042 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))) .done)
def c27543 : Cut := ⟨27543,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]⟩
def f27543 : AnnotatedLeaf := [⟨⟨33727276312471045,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨16221288660519758,[2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨22109029064937132,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27543 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,1) (.branch (0,0) .done (.branch (0,1) .done .done)) (.branch (0,1) .done .done))))
def c27583 : Cut := ⟨27583,[(66026219018932111,75458536021636699),(85775132743344838,86659412462348393),(0,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(6119317785085375,6799241983428195),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27583 : AnnotatedLeaf := [⟨⟨1950751904763663,[0, 9, 2, 11, 7]⟩,.terminal⟩,⟨⟨29586722515586802,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40520119617577469,[0, 9, 8, 2, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩]
def t27583 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done) .done))
def c27625 : Cut := ⟨27625,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-751932523000824),(16318180760227669,21757574346970226),(-10757644666964490,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f27625 : AnnotatedLeaf := [⟨⟨33687547718286203,[0, 2, 5, 3, 4, 10]⟩,(.cut 1 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28433053629614594,[11, 5, 6, 3, 4]⟩,.terminal⟩,⟨⟨9936992690027138,[11, 5, 3, 7, 4]⟩,.terminal⟩]
def t27625 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,0) (.branch (2,0) .done (.branch (1,1) .done (.branch (0,0) .done .done))) .done) .done))
def cuts : List Cut := [c24682,c26413,c26987,c27005,c27042,c27543,c27583,c27625]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f24682,t24682,c24682.box),(f26413,t26413,c26413.box),(f26987,t26987,c26987.box),(f27005,t27005,c27005.box),(f27042,t27042,c27042.box),(f27543,t27543,c27543.box),(f27583,t27583,c27583.box),(f27625,t27625,c27625.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check24682 : FifthStrict.CornerKernel.rawCheck f24682 t24682 c24682.box = true := check_of_batch batchCheckOK 0 rfl
theorem area24682 : StrictCut c24682 := physical c24682 f24682 t24682 check24682
theorem check26413 : FifthStrict.CornerKernel.rawCheck f26413 t26413 c26413.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26413 : StrictCut c26413 := physical c26413 f26413 t26413 check26413
theorem check26987 : FifthStrict.CornerKernel.rawCheck f26987 t26987 c26987.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26987 : StrictCut c26987 := physical c26987 f26987 t26987 check26987
theorem check27005 : FifthStrict.CornerKernel.rawCheck f27005 t27005 c27005.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27005 : StrictCut c27005 := physical c27005 f27005 t27005 check27005
theorem check27042 : FifthStrict.CornerKernel.rawCheck f27042 t27042 c27042.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27042 : StrictCut c27042 := physical c27042 f27042 t27042 check27042
theorem check27543 : FifthStrict.CornerKernel.rawCheck f27543 t27543 c27543.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27543 : StrictCut c27543 := physical c27543 f27543 t27543 check27543
theorem check27583 : FifthStrict.CornerKernel.rawCheck f27583 t27583 c27583.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27583 : StrictCut c27583 := physical c27583 f27583 t27583 check27583
theorem check27625 : FifthStrict.CornerKernel.rawCheck f27625 t27625 c27625.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27625 : StrictCut c27625 := physical c27625 f27625 t27625 check27625
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area24682
  · exact area26413
  · exact area26987
  · exact area27005
  · exact area27042
  · exact area27543
  · exact area27583
  · exact area27625
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0924
