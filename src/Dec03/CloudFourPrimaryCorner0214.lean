import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0214
def c6091 : Cut := ⟨6091,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6091 : AnnotatedLeaf := [⟨⟨32406799371808768,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨14815620687460864,[6, 2, 7, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨13772358398970624,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨11062815579687680,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t6091 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done))) .done) .done)
def c7386 : Cut := ⟨7386,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f7386 : AnnotatedLeaf := [⟨⟨28783057995697920,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9586984335474176,[6, 2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨13931493132230656,[0, 9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨19756058574525184,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t7386 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))))
def c7999 : Cut := ⟨7999,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f7999 : AnnotatedLeaf := [⟨⟨18232907591807232,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨40649853134557696,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨11748596716860416,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1426236594702592,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩]
def t7999 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) (.branch (2,0) (.branch (0,1) (.branch (1,0) .done .done) .done) .done) .done)) .done)
def c8650 : Cut := ⟨8650,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8650 : AnnotatedLeaf := [⟨⟨9036151322285056,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨1511112278103296,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨34501147112098048,[2, 7, 1, 11, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨27009183325441536,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t8650 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (2,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)
def c9008 : Cut := ⟨9008,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f9008 : AnnotatedLeaf := [⟨⟨23552967957944320,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨16398633082093056,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨23277044316416512,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨8828948681474048,[9, 6, 2, 1, 11, 8, 4, 0]⟩,.terminal⟩]
def t9008 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (2,3) (.branch (2,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done) .done) .done)
def c10034 : Cut := ⟨10034,[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10034 : AnnotatedLeaf := [⟨⟨6065073450171136,[0, 9, 3, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨23459148486577408,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨41574336755503104,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨959035345676288,[0, 9, 3, 1, 4, 7]⟩,.terminal⟩]
def t10034 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (0,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)) .done))
def c12542 : Cut := ⟨12542,[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f12542 : AnnotatedLeaf := [⟨⟨12204862816402944,[6, 4, 12, 0, 2, 10, 1]⟩,.terminal⟩,⟨⟨26353815095709184,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨23975106685935872,[4, 0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨9523809439879936,[6, 4, 12, 0, 2, 1]⟩,.terminal⟩]
def t12542 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done)))) .done)
def c15270 : Cut := ⟨15270,[(61310060517579817,63668139768255964),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f15270 : AnnotatedLeaf := [⟨⟨49326309153944320,[1, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩,⟨⟨6336791995341312,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨15588761764056576,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨805731124585728,[1, 4, 12, 0, 9, 7]⟩,.terminal⟩]
def t15270 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done)))
def cuts : List Cut := [c6091,c7386,c7999,c8650,c9008,c10034,c12542,c15270]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6091,t6091,c6091.box),(f7386,t7386,c7386.box),(f7999,t7999,c7999.box),(f8650,t8650,c8650.box),(f9008,t9008,c9008.box),(f10034,t10034,c10034.box),(f12542,t12542,c12542.box),(f15270,t15270,c15270.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6091 : FifthStrict.CornerKernel.rawCheck f6091 t6091 c6091.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6091 : StrictCut c6091 := physical c6091 f6091 t6091 check6091
theorem check7386 : FifthStrict.CornerKernel.rawCheck f7386 t7386 c7386.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7386 : StrictCut c7386 := physical c7386 f7386 t7386 check7386
theorem check7999 : FifthStrict.CornerKernel.rawCheck f7999 t7999 c7999.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7999 : StrictCut c7999 := physical c7999 f7999 t7999 check7999
theorem check8650 : FifthStrict.CornerKernel.rawCheck f8650 t8650 c8650.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8650 : StrictCut c8650 := physical c8650 f8650 t8650 check8650
theorem check9008 : FifthStrict.CornerKernel.rawCheck f9008 t9008 c9008.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9008 : StrictCut c9008 := physical c9008 f9008 t9008 check9008
theorem check10034 : FifthStrict.CornerKernel.rawCheck f10034 t10034 c10034.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10034 : StrictCut c10034 := physical c10034 f10034 t10034 check10034
theorem check12542 : FifthStrict.CornerKernel.rawCheck f12542 t12542 c12542.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12542 : StrictCut c12542 := physical c12542 f12542 t12542 check12542
theorem check15270 : FifthStrict.CornerKernel.rawCheck f15270 t15270 c15270.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15270 : StrictCut c15270 := physical c15270 f15270 t15270 check15270
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6091
  · exact area7386
  · exact area7999
  · exact area8650
  · exact area9008
  · exact area10034
  · exact area12542
  · exact area15270
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0214
