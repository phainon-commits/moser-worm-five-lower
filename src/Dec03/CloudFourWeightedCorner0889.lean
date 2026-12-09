import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0889
def c15472 : Cut := ⟨15472,[(68384298269608258,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15472 : AnnotatedLeaf := [⟨⟨4306133712938764,[2, 7, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4115442730052898,[2, 10, 1, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨9721948248056446,[2, 7, 10, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16027989897086978,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19671169534188163,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18214909915604684,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t15472 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) (.branch (2,1) .done .done) (.branch (2,1) .done .done))))
def c15739 : Cut := ⟨15739,[(63668139768255964,66026219018932111),(212227132560853208,215764251436867428),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f15739 : AnnotatedLeaf := [⟨⟨13379902673041792,[8, 10, 3, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9642424353719056,[0, 9, 2, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13232729576700576,[0, 9, 7, 8, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11175003848074240,[0, 9, 7, 2, 10, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14542346661920789,[0, 9, 7, 2, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10085186924471480,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15739 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done))) .done)
def c15949 : Cut := ⟨15949,[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15949 : AnnotatedLeaf := [⟨⟨764758774739575,[7, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1007429872369678,[2, 1, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨34003473790994363,[2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23611449428235914,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10088943420878678,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2581538750709726,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15949 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (0,1) .done .done) (.branch (2,1) (.branch (0,1) .done .done) .done)))
def c15950 : Cut := ⟨15950,[(56593902016227524,61310060517579817),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15950 : AnnotatedLeaf := [⟨⟨764758774739575,[7, 1, 4, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨1007429872369678,[2, 1, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨34003473790994363,[2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23611449428235914,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10088943420878678,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2581538750709726,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t15950 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (0,1) .done .done) (.branch (0,0) (.branch (0,1) .done .done) .done)))
def c16040 : Cut := ⟨16040,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-6458161865649292,0)]⟩
def f16040 : AnnotatedLeaf := [⟨⟨14014609150493239,[4, 6, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11569726978358097,[4, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22504286009052626,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4729736461530250,[4, 6, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨3462300235844793,[0, 6, 2, 7, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15776935202648928,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t16040 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (1,3) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)))
def c16162 : Cut := ⟨16162,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16162 : AnnotatedLeaf := [⟨⟨19539856838516195,[2, 1, 11, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨20494543722584248,[6, 2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6468940528795860,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨8617295036941011,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7999925675292781,[6, 2, 1, 3, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨8937032235797837,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t16162 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done))
def c16185 : Cut := ⟨16185,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-3229080932824647,0)]⟩
def f16185 : AnnotatedLeaf := [⟨⟨2297335673488794,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨928058144306524,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19481103814526242,[6, 2, 7, 1, 11, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17970568252929315,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17469477798434525,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨13911050354242532,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16185 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done) .done)
def c16253 : Cut := ⟨16253,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,10611356628042660),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16253 : AnnotatedLeaf := [⟨⟨22075243442895812,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20292898059951785,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3274787428285660,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8935962621807900,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8638706599360118,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8839995885626657,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t16253 : CornerProof.Search := (.branch (1,3) (.branch (0,3) (.branch (1,1) (.branch (0,0) .done .done) .done) .done) (.branch (0,3) .done .done))
def cuts : List Cut := [c15472,c15739,c15949,c15950,c16040,c16162,c16185,c16253]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15472,t15472,c15472.box),(f15739,t15739,c15739.box),(f15949,t15949,c15949.box),(f15950,t15950,c15950.box),(f16040,t16040,c16040.box),(f16162,t16162,c16162.box),(f16185,t16185,c16185.box),(f16253,t16253,c16253.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15472 : FifthStrict.CornerKernel.rawCheck f15472 t15472 c15472.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15472 : StrictCut c15472 := physical c15472 f15472 t15472 check15472
theorem check15739 : FifthStrict.CornerKernel.rawCheck f15739 t15739 c15739.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15739 : StrictCut c15739 := physical c15739 f15739 t15739 check15739
theorem check15949 : FifthStrict.CornerKernel.rawCheck f15949 t15949 c15949.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15949 : StrictCut c15949 := physical c15949 f15949 t15949 check15949
theorem check15950 : FifthStrict.CornerKernel.rawCheck f15950 t15950 c15950.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15950 : StrictCut c15950 := physical c15950 f15950 t15950 check15950
theorem check16040 : FifthStrict.CornerKernel.rawCheck f16040 t16040 c16040.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16040 : StrictCut c16040 := physical c16040 f16040 t16040 check16040
theorem check16162 : FifthStrict.CornerKernel.rawCheck f16162 t16162 c16162.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16162 : StrictCut c16162 := physical c16162 f16162 t16162 check16162
theorem check16185 : FifthStrict.CornerKernel.rawCheck f16185 t16185 c16185.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16185 : StrictCut c16185 := physical c16185 f16185 t16185 check16185
theorem check16253 : FifthStrict.CornerKernel.rawCheck f16253 t16253 c16253.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16253 : StrictCut c16253 := physical c16253 f16253 t16253 check16253
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15472
  · exact area15739
  · exact area15949
  · exact area15950
  · exact area16040
  · exact area16162
  · exact area16185
  · exact area16253
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0889
