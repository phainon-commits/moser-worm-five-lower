import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0611
def c13110 : Cut := ⟨13110,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,10611356628042660),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(1359848396685639,5439393586742556),(-4305441243766195,0)]⟩
def f13110 : AnnotatedLeaf := [⟨⟨3939127385217538,[0, 6, 2, 7, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5639524330810864,[0, 9, 2, 7, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23599806434248860,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3892648291508036,[0, 6, 2, 7, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨8241109215951566,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26745378380191070,[0, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t13110 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c13393 : Cut := ⟨13393,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-6458161865649292,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f13393 : AnnotatedLeaf := [⟨⟨19585023547265485,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2165217786589877,[0, 9, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨6533673612515021,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14137429229860660,[9, 2, 10, 1, 5, 0]⟩,.terminal⟩,⟨⟨2818710556878042,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26817539304818848,[2, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t13393 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c13415 : Cut := ⟨13415,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13415 : AnnotatedLeaf := [⟨⟨5515911401736244,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6789128664076175,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22381250189248655,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4351917238999153,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16416927334175741,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16602459209691965,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t13415 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done .done) .done))
def c13416 : Cut := ⟨13416,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13416 : AnnotatedLeaf := [⟨⟨10582075557039618,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3658158544705563,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6984159610968202,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28814060204516831,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6544903146572389,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15474236974125330,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t13416 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c13417 : Cut := ⟨13417,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f13417 : AnnotatedLeaf := [⟨⟨15401806754794395,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5494640144091435,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7641307423672188,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16202935951606268,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17930672196895930,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9386231566867717,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t13417 : CornerProof.Search := (.branch (1,3) (.branch (2,3) .done .done) (.branch (2,1) .done .done))
def c15266 : Cut := ⟨15266,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15266 : AnnotatedLeaf := [⟨⟨14691962409260815,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5246487836209161,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3506851064830990,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19058351979310533,[2, 7, 10, 1, 4, 5, 12, 0, 6]⟩,(.cut 1 6 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨5314742374480701,[2, 7, 1, 4, 5, 12, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24239198373835733,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15266 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) .done .done)))
def c15336 : Cut := ⟨15336,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f15336 : AnnotatedLeaf := [⟨⟨9969959533732688,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19539666226640299,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9253551693539347,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15374220714521852,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5866140630335206,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12054055239158541,[6, 2, 7, 10, 1, 11, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t15336 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c15356 : Cut := ⟨15356,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15356 : AnnotatedLeaf := [⟨⟨4930189884434850,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6712441808679316,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨27459725977831813,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19072600469913763,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2042383802149190,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11840252094919002,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t15356 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) .done .done)))
def cuts : List Cut := [c13110,c13393,c13415,c13416,c13417,c15266,c15336,c15356]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13110,t13110,c13110.box),(f13393,t13393,c13393.box),(f13415,t13415,c13415.box),(f13416,t13416,c13416.box),(f13417,t13417,c13417.box),(f15266,t15266,c15266.box),(f15336,t15336,c15336.box),(f15356,t15356,c15356.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13110 : FifthStrict.CornerKernel.rawCheck f13110 t13110 c13110.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13110 : StrictCut c13110 := physical c13110 f13110 t13110 check13110
theorem check13393 : FifthStrict.CornerKernel.rawCheck f13393 t13393 c13393.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13393 : StrictCut c13393 := physical c13393 f13393 t13393 check13393
theorem check13415 : FifthStrict.CornerKernel.rawCheck f13415 t13415 c13415.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13415 : StrictCut c13415 := physical c13415 f13415 t13415 check13415
theorem check13416 : FifthStrict.CornerKernel.rawCheck f13416 t13416 c13416.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13416 : StrictCut c13416 := physical c13416 f13416 t13416 check13416
theorem check13417 : FifthStrict.CornerKernel.rawCheck f13417 t13417 c13417.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13417 : StrictCut c13417 := physical c13417 f13417 t13417 check13417
theorem check15266 : FifthStrict.CornerKernel.rawCheck f15266 t15266 c15266.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15266 : StrictCut c15266 := physical c15266 f15266 t15266 check15266
theorem check15336 : FifthStrict.CornerKernel.rawCheck f15336 t15336 c15336.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15336 : StrictCut c15336 := physical c15336 f15336 t15336 check15336
theorem check15356 : FifthStrict.CornerKernel.rawCheck f15356 t15356 c15356.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15356 : StrictCut c15356 := physical c15356 f15356 t15356 check15356
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13110
  · exact area13393
  · exact area13415
  · exact area13416
  · exact area13417
  · exact area15266
  · exact area15336
  · exact area15356
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0611
