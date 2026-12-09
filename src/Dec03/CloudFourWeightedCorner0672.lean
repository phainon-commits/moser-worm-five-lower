import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0672
def c11031 : Cut := ⟨11031,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11031 : AnnotatedLeaf := [⟨⟨49040427150556063,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨9703808406997692,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨13313358480374180,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t11031 : CornerProof.Search := (.branch (1,1) (.branch (0,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done) .done)
def c11128 : Cut := ⟨11128,[(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11128 : AnnotatedLeaf := [⟨⟨4194536608148884,[5, 10, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7183514864225315,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨60679542565553736,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t11128 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))))
def c11264 : Cut := ⟨11264,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(14148475504056880,17685594380071100),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f11264 : AnnotatedLeaf := [⟨⟨13683530590738002,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23449537311469383,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨34924526135720550,[9, 7, 1, 8, 5, 0]⟩,(.rotate 3 .terminal)⟩]
def t11264 : CornerProof.Search := (.branch (1,0) (.branch (2,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)
def c11314 : Cut := ⟨11314,[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(0,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f11314 : AnnotatedLeaf := [⟨⟨46851681983052050,[0, 9, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13041960830247322,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12163951224628562,[2, 7, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t11314 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)
def c11339 : Cut := ⟨11339,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f11339 : AnnotatedLeaf := [⟨⟨24226079496220713,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨46178247443608423,[0, 9, 6, 2, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1653267098098799,[2, 1, 3, 5, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t11339 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (0,3) .done .done))) .done)
def c11519 : Cut := ⟨11519,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f11519 : AnnotatedLeaf := [⟨⟨33186031187237867,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨27641669213590034,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11229893637100034,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t11519 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done .done)) .done) .done)
def c11554 : Cut := ⟨11554,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f11554 : AnnotatedLeaf := [⟨⟨4518212551671630,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨21774370345396491,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨45765011140859814,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t11554 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))
def c11771 : Cut := ⟨11771,[(0,4716158501352293),(120262041784483484,122030601222490594),(0,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-5439393586742557,-1359848396685640),(0,6458161865649291)]⟩
def f11771 : AnnotatedLeaf := [⟨⟨33439771340118513,[0, 2, 8, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨33262105127452281,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5355717570357141,[9, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t11771 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done))
def cuts : List Cut := [c11031,c11128,c11264,c11314,c11339,c11519,c11554,c11771]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11031,t11031,c11031.box),(f11128,t11128,c11128.box),(f11264,t11264,c11264.box),(f11314,t11314,c11314.box),(f11339,t11339,c11339.box),(f11519,t11519,c11519.box),(f11554,t11554,c11554.box),(f11771,t11771,c11771.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11031 : FifthStrict.CornerKernel.rawCheck f11031 t11031 c11031.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11031 : StrictCut c11031 := physical c11031 f11031 t11031 check11031
theorem check11128 : FifthStrict.CornerKernel.rawCheck f11128 t11128 c11128.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11128 : StrictCut c11128 := physical c11128 f11128 t11128 check11128
theorem check11264 : FifthStrict.CornerKernel.rawCheck f11264 t11264 c11264.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11264 : StrictCut c11264 := physical c11264 f11264 t11264 check11264
theorem check11314 : FifthStrict.CornerKernel.rawCheck f11314 t11314 c11314.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11314 : StrictCut c11314 := physical c11314 f11314 t11314 check11314
theorem check11339 : FifthStrict.CornerKernel.rawCheck f11339 t11339 c11339.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11339 : StrictCut c11339 := physical c11339 f11339 t11339 check11339
theorem check11519 : FifthStrict.CornerKernel.rawCheck f11519 t11519 c11519.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11519 : StrictCut c11519 := physical c11519 f11519 t11519 check11519
theorem check11554 : FifthStrict.CornerKernel.rawCheck f11554 t11554 c11554.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11554 : StrictCut c11554 := physical c11554 f11554 t11554 check11554
theorem check11771 : FifthStrict.CornerKernel.rawCheck f11771 t11771 c11771.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11771 : StrictCut c11771 := physical c11771 f11771 t11771 check11771
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11031
  · exact area11128
  · exact area11264
  · exact area11314
  · exact area11339
  · exact area11519
  · exact area11554
  · exact area11771
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0672
