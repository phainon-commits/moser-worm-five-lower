import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0745
def c20413 : Cut := ⟨20413,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20413 : AnnotatedLeaf := [⟨⟨14294405920133158,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15441774451518028,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨15708148606742906,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19966923339256280,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6646341720277562,[0, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t20413 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done))
def c20550 : Cut := ⟨20550,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20550 : AnnotatedLeaf := [⟨⟨27114568949123476,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14229971731249632,[0, 6, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨18287102510018257,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9216473252018057,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3209477595518510,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t20550 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,1) .done .done) .done)))
def c20559 : Cut := ⟨20559,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f20559 : AnnotatedLeaf := [⟨⟨12188862819735304,[2, 1, 9, 4, 11, 0]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29233365375846335,[2, 7, 12, 1, 9, 4, 11, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7407672773272333,[0, 2, 7, 12, 1, 5]⟩,.terminal⟩,⟨⟨14695536393863929,[2, 12, 1, 8, 4, 11, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8532156675210033,[2, 12, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t20559 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done .done) (.branch (2,0) (.branch (1,0) .done .done) .done))
def c20619 : Cut := ⟨20619,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f20619 : AnnotatedLeaf := [⟨⟨23820488724712725,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3941447639745560,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12661425829054529,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2218246411194268,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29415985433220851,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t20619 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))
def c20635 : Cut := ⟨20635,[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(0,14148475504056880),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f20635 : AnnotatedLeaf := [⟨⟨69017461014980070,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨782582941200797,[0, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1077612167522769,[0, 6, 2, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨137665456948709,[0, 6, 2, 1, 3, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1042272457275590,[9, 6, 2, 1, 3, 8, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t20635 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done))
def c20658 : Cut := ⟨20658,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f20658 : AnnotatedLeaf := [⟨⟨8354372008391360,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17405270951324624,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1111633079683866,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨34555461334404309,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10630856664123775,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t20658 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done .done) .done)))
def c20700 : Cut := ⟨20700,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f20700 : AnnotatedLeaf := [⟨⟨8782770545847906,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨8797110655579800,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20277978370698146,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22691948267336581,[2, 7, 10, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11507786198465500,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20700 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))
def c20754 : Cut := ⟨20754,[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,7074237752028440),(-4079545190056918,0),(-4843621399236970,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20754 : AnnotatedLeaf := [⟨⟨13737040113987963,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18947118328830080,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12127671222709111,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3345691589795344,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23900072782605436,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20754 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (0,0) .done .done) .done)) .done)
def cuts : List Cut := [c20413,c20550,c20559,c20619,c20635,c20658,c20700,c20754]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20413,t20413,c20413.box),(f20550,t20550,c20550.box),(f20559,t20559,c20559.box),(f20619,t20619,c20619.box),(f20635,t20635,c20635.box),(f20658,t20658,c20658.box),(f20700,t20700,c20700.box),(f20754,t20754,c20754.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20413 : FifthStrict.CornerKernel.rawCheck f20413 t20413 c20413.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20413 : StrictCut c20413 := physical c20413 f20413 t20413 check20413
theorem check20550 : FifthStrict.CornerKernel.rawCheck f20550 t20550 c20550.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20550 : StrictCut c20550 := physical c20550 f20550 t20550 check20550
theorem check20559 : FifthStrict.CornerKernel.rawCheck f20559 t20559 c20559.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20559 : StrictCut c20559 := physical c20559 f20559 t20559 check20559
theorem check20619 : FifthStrict.CornerKernel.rawCheck f20619 t20619 c20619.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20619 : StrictCut c20619 := physical c20619 f20619 t20619 check20619
theorem check20635 : FifthStrict.CornerKernel.rawCheck f20635 t20635 c20635.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20635 : StrictCut c20635 := physical c20635 f20635 t20635 check20635
theorem check20658 : FifthStrict.CornerKernel.rawCheck f20658 t20658 c20658.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20658 : StrictCut c20658 := physical c20658 f20658 t20658 check20658
theorem check20700 : FifthStrict.CornerKernel.rawCheck f20700 t20700 c20700.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20700 : StrictCut c20700 := physical c20700 f20700 t20700 check20700
theorem check20754 : FifthStrict.CornerKernel.rawCheck f20754 t20754 c20754.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20754 : StrictCut c20754 := physical c20754 f20754 t20754 check20754
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20413
  · exact area20550
  · exact area20559
  · exact area20619
  · exact area20635
  · exact area20658
  · exact area20700
  · exact area20754
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0745
