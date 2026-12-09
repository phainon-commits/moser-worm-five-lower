import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0141
def c2428 : Cut := ⟨2428,[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-23117422743655867,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-13598483966856393),(-11771219755068911,-5408922591951738),(-5439393586742557,0),(0,2152720621883097)]⟩
def f2428 : AnnotatedLeaf := [⟨⟨9762584417360143,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16704065533374620,[4, 9, 5, 10, 1, 7]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6303424019117958,[4, 5, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12300280949956590,[4, 9, 5, 6, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26987239118118623,[4, 5, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2428 : CornerProof.Search := (.branch (1,0) .done .done)
def c2461 : Cut := ⟨2461,[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f2461 : AnnotatedLeaf := [⟨⟨841059479361367,[8, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12721150897266903,[8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨5222289455003543,[0, 7, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31643699171821688,[0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21629395034474433,[4, 7, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t2461 : CornerProof.Search := (.branch (1,1) .done .done)
def c2584 : Cut := ⟨2584,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3767261088295421),(-9518938776799475,-8159090380113836),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f2584 : AnnotatedLeaf := [⟨⟨30736548714184156,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7065148016227031,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17730169059181634,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8038372076649312,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8487356171685801,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩]
def t2584 : CornerProof.Search := (.branch (1,0) .done .done)
def c2684 : Cut := ⟨2684,[(66026219018932111,75458536021636699),(339563412097365133,360786125353450453),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-11912916690288854,-10763603109415486),(-16318180760227671,-5439393586742557),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]⟩
def f2684 : AnnotatedLeaf := [⟨⟨17799646270777063,[9, 2, 7, 1, 5, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12968023613868915,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23420283225326677,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8026156945365596,[9, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨9843483982589683,[2, 7, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t2684 : CornerProof.Search := (.branch (0,3) .done .done)
def c2840 : Cut := ⟨2840,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(1768559438007110,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,1076360310941548)]⟩
def f2840 : AnnotatedLeaf := [⟨⟨17840704255514311,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3996012460197246,[2, 7, 1, 4, 9, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13172102609687343,[2, 7, 1, 8, 4, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12831892551327649,[2, 7, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24216882161201385,[4, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t2840 : CornerProof.Search := (.branch (1,0) .done .done)
def c2881 : Cut := ⟨2881,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f2881 : AnnotatedLeaf := [⟨⟨15464759712245683,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11202168673958238,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨19525452361827373,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8408306316486908,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17456906973409732,[0, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t2881 : CornerProof.Search := (.branch (1,3) .done .done)
def c3197 : Cut := ⟨3197,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3197 : AnnotatedLeaf := [⟨⟨25063761542165234,[0, 2, 7, 10, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2955791485579707,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨30897515754444801,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2400780188796136,[0, 6, 2, 7, 10, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨10739745066942054,[0, 9, 6, 2, 7, 10, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t3197 : CornerProof.Search := (.branch (1,0) .done .done)
def c3365 : Cut := ⟨3365,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f3365 : AnnotatedLeaf := [⟨⟨13333128260598891,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨253575717197475,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨7149571983288989,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨39294075108110769,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12027242968731810,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t3365 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c2428,c2461,c2584,c2684,c2840,c2881,c3197,c3365]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2428,t2428,c2428.box),(f2461,t2461,c2461.box),(f2584,t2584,c2584.box),(f2684,t2684,c2684.box),(f2840,t2840,c2840.box),(f2881,t2881,c2881.box),(f3197,t3197,c3197.box),(f3365,t3365,c3365.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2428 : FifthStrict.CornerKernel.rawCheck f2428 t2428 c2428.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2428 : StrictCut c2428 := physical c2428 f2428 t2428 check2428
theorem check2461 : FifthStrict.CornerKernel.rawCheck f2461 t2461 c2461.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2461 : StrictCut c2461 := physical c2461 f2461 t2461 check2461
theorem check2584 : FifthStrict.CornerKernel.rawCheck f2584 t2584 c2584.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2584 : StrictCut c2584 := physical c2584 f2584 t2584 check2584
theorem check2684 : FifthStrict.CornerKernel.rawCheck f2684 t2684 c2684.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2684 : StrictCut c2684 := physical c2684 f2684 t2684 check2684
theorem check2840 : FifthStrict.CornerKernel.rawCheck f2840 t2840 c2840.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2840 : StrictCut c2840 := physical c2840 f2840 t2840 check2840
theorem check2881 : FifthStrict.CornerKernel.rawCheck f2881 t2881 c2881.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2881 : StrictCut c2881 := physical c2881 f2881 t2881 check2881
theorem check3197 : FifthStrict.CornerKernel.rawCheck f3197 t3197 c3197.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3197 : StrictCut c3197 := physical c3197 f3197 t3197 check3197
theorem check3365 : FifthStrict.CornerKernel.rawCheck f3365 t3365 c3365.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3365 : StrictCut c3365 := physical c3365 f3365 t3365 check3365
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2428
  · exact area2461
  · exact area2584
  · exact area2684
  · exact area2840
  · exact area2881
  · exact area3197
  · exact area3365
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0141
