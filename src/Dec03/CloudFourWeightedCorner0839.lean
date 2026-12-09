import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0839
def c16731 : Cut := ⟨16731,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f16731 : AnnotatedLeaf := [⟨⟨21827917762903586,[0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4324956241671516,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13297041902895419,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32607678130457414,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16731 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) .done .done)))) .done)
def c16767 : Cut := ⟨16767,[(70152857707615368,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16767 : AnnotatedLeaf := [⟨⟨25513209735101161,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10072892663864323,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨11390025138660294,[2, 1, 5, 0, 9, 6]⟩,.terminal⟩,⟨⟨25081466500302156,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t16767 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)))
def c16954 : Cut := ⟨16954,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16954 : AnnotatedLeaf := [⟨⟨812925169071069,[5, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨9274690662695053,[5, 6, 10, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨45305231763665115,[5, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16664746442496696,[0, 2, 1, 11, 7, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t16954 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (0,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done)
def c16996 : Cut := ⟨16996,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f16996 : AnnotatedLeaf := [⟨⟨22698498518807411,[0, 9, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2321454791365169,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11884627311215127,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35153013416540228,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t16996 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))) .done)
def c17079 : Cut := ⟨17079,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17079 : AnnotatedLeaf := [⟨⟨19582129334418822,[0, 8, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨33980178257437663,[5, 3, 7, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1480201762984955,[5, 10, 3, 4, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17015084683086494,[0, 5, 10, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t17079 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)) .done)
def c17170 : Cut := ⟨17170,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]⟩
def f17170 : AnnotatedLeaf := [⟨⟨4245243181030647,[9, 5, 10, 1, 6, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3737741761886801,[9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29099904177555038,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34974704917455447,[4, 7, 0, 2, 5, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩]
def t17170 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,1) .done (.branch (1,1) .done .done)))))
def c17334 : Cut := ⟨17334,[(61310060517579817,66026219018932111),(205152894808824767,212227132560853208),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17334 : AnnotatedLeaf := [⟨⟨14401370936617225,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨122900927987931,[0, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨54602413474956851,[0, 7, 8, 10, 1, 3, 6, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2930908698365926,[0, 9, 7, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t17334 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done .done))) .done) .done)
def c17352 : Cut := ⟨17352,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f17352 : AnnotatedLeaf := [⟨⟨28405119538131949,[0, 7, 8, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨28562883082879171,[0, 2, 10, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨1961974008381968,[0, 9, 7, 8, 1, 3, 6, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨13127617408534846,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t17352 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,0) .done .done) .done))) .done)
def cuts : List Cut := [c16731,c16767,c16954,c16996,c17079,c17170,c17334,c17352]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16731,t16731,c16731.box),(f16767,t16767,c16767.box),(f16954,t16954,c16954.box),(f16996,t16996,c16996.box),(f17079,t17079,c17079.box),(f17170,t17170,c17170.box),(f17334,t17334,c17334.box),(f17352,t17352,c17352.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16731 : FifthStrict.CornerKernel.rawCheck f16731 t16731 c16731.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16731 : StrictCut c16731 := physical c16731 f16731 t16731 check16731
theorem check16767 : FifthStrict.CornerKernel.rawCheck f16767 t16767 c16767.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16767 : StrictCut c16767 := physical c16767 f16767 t16767 check16767
theorem check16954 : FifthStrict.CornerKernel.rawCheck f16954 t16954 c16954.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16954 : StrictCut c16954 := physical c16954 f16954 t16954 check16954
theorem check16996 : FifthStrict.CornerKernel.rawCheck f16996 t16996 c16996.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16996 : StrictCut c16996 := physical c16996 f16996 t16996 check16996
theorem check17079 : FifthStrict.CornerKernel.rawCheck f17079 t17079 c17079.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17079 : StrictCut c17079 := physical c17079 f17079 t17079 check17079
theorem check17170 : FifthStrict.CornerKernel.rawCheck f17170 t17170 c17170.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17170 : StrictCut c17170 := physical c17170 f17170 t17170 check17170
theorem check17334 : FifthStrict.CornerKernel.rawCheck f17334 t17334 c17334.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17334 : StrictCut c17334 := physical c17334 f17334 t17334 check17334
theorem check17352 : FifthStrict.CornerKernel.rawCheck f17352 t17352 c17352.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17352 : StrictCut c17352 := physical c17352 f17352 t17352 check17352
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16731
  · exact area16767
  · exact area16954
  · exact area16996
  · exact area17079
  · exact area17170
  · exact area17334
  · exact area17352
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0839
