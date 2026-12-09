import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0381
def c15546 : Cut := ⟨15546,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f15546 : AnnotatedLeaf := [⟨⟨21178906542619015,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨6165411100450798,[11, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨13099870275983873,[0, 2, 12, 1, 7, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9350945539528096,[0, 2, 12, 1, 7]⟩,.terminal⟩,⟨⟨22262460579346152,[0, 5, 1, 3, 7]⟩,.terminal⟩]
def t15546 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c15560 : Cut := ⟨15560,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f15560 : AnnotatedLeaf := [⟨⟨15530297190351848,[0, 8, 5, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨11925682990109364,[5, 1, 3, 7, 0, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17023701131023852,[0, 9, 5, 10, 1, 3, 7, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8718954395012878,[0, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18858958331429991,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t15560 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done .done) .done)
def c15601 : Cut := ⟨15601,[(0,2358079250676146),(118493482346476374,120262041784483484),(0,10611356628042660),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(189239094614287,6458161865649291)]⟩
def f15601 : AnnotatedLeaf := [⟨⟨10575943517262509,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2332848177846476,[0, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3911300255609565,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨42817119646793235,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12420382440416148,[9, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t15601 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c15714 : Cut := ⟨15714,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f15714 : AnnotatedLeaf := [⟨⟨8729235212242240,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7697783427690543,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11589950302412812,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26050041548872297,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17990583546710042,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t15714 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c15834 : Cut := ⟨15834,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f15834 : AnnotatedLeaf := [⟨⟨15543350567627007,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10051400117348225,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23482150362358167,[2, 1, 8, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8390647026209152,[2, 7, 10, 1, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14590045964385384,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t15834 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c15872 : Cut := ⟨15872,[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-2432263734497596),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f15872 : AnnotatedLeaf := [⟨⟨6426661894842272,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨25152400669543839,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19944933307088953,[0, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨13946698773169269,[0, 9, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨6586899393283600,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t15872 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done .done) .done)
def c15921 : Cut := ⟨15921,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15921 : AnnotatedLeaf := [⟨⟨3544781537321060,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9455998594106368,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21562264616231026,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10644542058556240,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26850007231713240,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15921 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c16086 : Cut := ⟨16086,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f16086 : AnnotatedLeaf := [⟨⟨8063052739356024,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29960975607788962,[4, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13926650174833397,[4, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11597621842104466,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8509293673845084,[0, 6, 2, 7, 1, 12, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t16086 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c15546,c15560,c15601,c15714,c15834,c15872,c15921,c16086]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15546,t15546,c15546.box),(f15560,t15560,c15560.box),(f15601,t15601,c15601.box),(f15714,t15714,c15714.box),(f15834,t15834,c15834.box),(f15872,t15872,c15872.box),(f15921,t15921,c15921.box),(f16086,t16086,c16086.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15546 : FifthStrict.CornerKernel.rawCheck f15546 t15546 c15546.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15546 : StrictCut c15546 := physical c15546 f15546 t15546 check15546
theorem check15560 : FifthStrict.CornerKernel.rawCheck f15560 t15560 c15560.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15560 : StrictCut c15560 := physical c15560 f15560 t15560 check15560
theorem check15601 : FifthStrict.CornerKernel.rawCheck f15601 t15601 c15601.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15601 : StrictCut c15601 := physical c15601 f15601 t15601 check15601
theorem check15714 : FifthStrict.CornerKernel.rawCheck f15714 t15714 c15714.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15714 : StrictCut c15714 := physical c15714 f15714 t15714 check15714
theorem check15834 : FifthStrict.CornerKernel.rawCheck f15834 t15834 c15834.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15834 : StrictCut c15834 := physical c15834 f15834 t15834 check15834
theorem check15872 : FifthStrict.CornerKernel.rawCheck f15872 t15872 c15872.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15872 : StrictCut c15872 := physical c15872 f15872 t15872 check15872
theorem check15921 : FifthStrict.CornerKernel.rawCheck f15921 t15921 c15921.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15921 : StrictCut c15921 := physical c15921 f15921 t15921 check15921
theorem check16086 : FifthStrict.CornerKernel.rawCheck f16086 t16086 c16086.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16086 : StrictCut c16086 := physical c16086 f16086 t16086 check16086
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15546
  · exact area15560
  · exact area15601
  · exact area15714
  · exact area15834
  · exact area15872
  · exact area15921
  · exact area16086
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0381
