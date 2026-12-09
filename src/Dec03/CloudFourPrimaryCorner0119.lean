import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0119
def c31466 : Cut := ⟨31466,[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(7074237752028440,7958517471031995),(16998104958570488,17338067057741898),(-6458161865649292,-5919981710178518),(9518938776799473,10878787173485113),(-11301783264886261,-9687242798473938),(4079545190056917,4759469388399736),(-1614540466412324,-1076360310941549)]⟩
def f31466 : AnnotatedLeaf := [⟨⟨24157768164732416,[11, 5, 12, 0, 6, 7, 10, 1]⟩,.terminal⟩,⟨⟨20390681107113216,[5, 0, 9, 6, 7, 10, 1, 3]⟩,.terminal⟩,⟨⟨3500442506398720,[11, 4, 12, 0, 9, 6, 7, 10, 1]⟩,.terminal⟩,⟨⟨24008702259683584,[0, 2, 7, 3, 5]⟩,.terminal⟩]
def t31466 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def c35022 : Cut := ⟨35022,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(0,1076360310941548)]⟩
def f35022 : AnnotatedLeaf := [⟨⟨21243211067194368,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨25295908937071872,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨1407240215492864,[0, 2, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨24111233818168832,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩]
def t35022 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (0,3) .done .done) .done) .done)
def c339 : Cut := ⟨339,[(56593902016227524,61310060517579817),(89312251619359058,90196531338362613),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f339 : AnnotatedLeaf := [⟨⟨24806010332722432,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33279779473045248,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2005795981115904,[0, 2, 5, 1, 7]⟩,.terminal⟩,⟨⟨6178006605386240,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨5788001645658112,[0, 2, 1, 4, 7]⟩,.terminal⟩]
def t339 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c498 : Cut := ⟨498,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-16658142859399081,-16488161809813376),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f498 : AnnotatedLeaf := [⟨⟨41867470080726784,[6, 4, 7, 8, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6677898656978176,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨4573422919112704,[4, 7, 8, 1, 6]⟩,.terminal⟩,⟨⟨18002286221484544,[4, 0, 8, 1, 6]⟩,.terminal⟩,⟨⟨936516159625728,[4, 8, 2, 5, 1, 6]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t498 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) (.branch (1,3) .done .done) .done))
def c976 : Cut := ⟨976,[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(0,134545038867693)]⟩
def f976 : AnnotatedLeaf := [⟨⟨29200045979621376,[12, 0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16674715701807104,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11042755004000512,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨701432253688576,[2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨14438645098810368,[12, 0, 6, 2, 1, 8, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t976 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (0,1) .done .done) .done) .done)
def c1139 : Cut := ⟨1139,[(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,169981049585704),(-1614540466412324,-1076360310941549)]⟩
def f1139 : AnnotatedLeaf := [⟨⟨22084041561946112,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19536575357331968,[6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18198781196771584,[11, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6163031514403328,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6075164407474944,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t1139 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c1147 : Cut := ⟨1147,[(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,6189958033024885),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,169981049585704),(-1614540466412324,-1076360310941549)]⟩
def f1147 : AnnotatedLeaf := [⟨⟨22084041561946112,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨19536575357331968,[6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18198781196771584,[11, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6163031514403328,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6075164407474944,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t1147 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c1166 : Cut := ⟨1166,[(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(1768559438007110,3537118876014220),(4079545190056917,5439393586742556),(-5381801554707744,-4843621399236970),(0,679924198342819),(-6458161865649292,-5381801554707744),(-339962099171410,0),(-2152720621883098,-1076360310941549)]⟩
def f1166 : AnnotatedLeaf := [⟨⟨40038165287851776,[12, 0, 9, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21069255354212096,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2287608589044224,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7392955273577728,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1269609533242112,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t1166 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c31466,c35022,c339,c498,c976,c1139,c1147,c1166]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31466,t31466,c31466.box),(f35022,t35022,c35022.box),(f339,t339,c339.box),(f498,t498,c498.box),(f976,t976,c976.box),(f1139,t1139,c1139.box),(f1147,t1147,c1147.box),(f1166,t1166,c1166.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31466 : FifthStrict.CornerKernel.rawCheck f31466 t31466 c31466.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31466 : StrictCut c31466 := physical c31466 f31466 t31466 check31466
theorem check35022 : FifthStrict.CornerKernel.rawCheck f35022 t35022 c35022.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35022 : StrictCut c35022 := physical c35022 f35022 t35022 check35022
theorem check339 : FifthStrict.CornerKernel.rawCheck f339 t339 c339.box = true := check_of_batch batchCheckOK 2 rfl
theorem area339 : StrictCut c339 := physical c339 f339 t339 check339
theorem check498 : FifthStrict.CornerKernel.rawCheck f498 t498 c498.box = true := check_of_batch batchCheckOK 3 rfl
theorem area498 : StrictCut c498 := physical c498 f498 t498 check498
theorem check976 : FifthStrict.CornerKernel.rawCheck f976 t976 c976.box = true := check_of_batch batchCheckOK 4 rfl
theorem area976 : StrictCut c976 := physical c976 f976 t976 check976
theorem check1139 : FifthStrict.CornerKernel.rawCheck f1139 t1139 c1139.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1139 : StrictCut c1139 := physical c1139 f1139 t1139 check1139
theorem check1147 : FifthStrict.CornerKernel.rawCheck f1147 t1147 c1147.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1147 : StrictCut c1147 := physical c1147 f1147 t1147 check1147
theorem check1166 : FifthStrict.CornerKernel.rawCheck f1166 t1166 c1166.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1166 : StrictCut c1166 := physical c1166 f1166 t1166 check1166
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31466
  · exact area35022
  · exact area339
  · exact area498
  · exact area976
  · exact area1139
  · exact area1147
  · exact area1166
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0119
