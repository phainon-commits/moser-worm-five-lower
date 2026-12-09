import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0212
def c27920 : Cut := ⟨27920,[(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]⟩
def f27920 : AnnotatedLeaf := [⟨⟨21433098073072896,[0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨33627980230585344,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨16996515734269696,[9, 2, 10, 1, 6, 4, 7, 0]⟩,.terminal⟩]
def t27920 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done) .done))
def c30160 : Cut := ⟨30160,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(10611356628042660,11495636347046215),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2215499359536761)]⟩
def f30160 : AnnotatedLeaf := [⟨⟨22530057832102656,[11, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44946602097880320,[11, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨4580934107944960,[0, 2, 7, 10, 1, 11]⟩,.terminal⟩]
def t30160 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done (.branch (2,3) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)) .done))
def c31977 : Cut := ⟨31977,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f31977 : AnnotatedLeaf := [⟨⟨60808907266594304,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨8117258153376000,[0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨3131428617957632,[0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩]
def t31977 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,3) (.branch (2,1) .done .done) .done) .done))) .done)
def c34406 : Cut := ⟨34406,[(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(14958332363542030,15638256561884849),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f34406 : AnnotatedLeaf := [⟨⟨39234484196076032,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨22024190346436864,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨10798919495415040,[0, 8, 2, 1, 4]⟩,.terminal⟩]
def t34406 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,2) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done)))
def c890 : Cut := ⟨890,[(60131020892241743,61310060517579817),(332931314204838469,333373454064340247),(3537118876014220,4421398595017775),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,-269090077735388)]⟩
def f890 : AnnotatedLeaf := [⟨⟨27719103869650176,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18603726522387968,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13296225708944896,[8, 5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12438537936944896,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def t890 : CornerProof.Search := (.branch (0,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) .done)))
def c1398 : Cut := ⟨1398,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(4863538454519552,5305678314021330),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-9518938776799475,-8159090380113836),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]⟩
def f1398 : AnnotatedLeaf := [⟨⟨22540809606179072,[7, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24605477918596096,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24320528741149184,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨590777772003584,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t1398 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done))))
def c2015 : Cut := ⟨2015,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-13258521867684984,-12918559768513574),(-10225422953944712,-9687242798473938),(-2549715743785575,-2379734694199870),(-2690900777353873,-2152720621883098)]⟩
def f2015 : AnnotatedLeaf := [⟨⟨34698190967959552,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17199423554008064,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12154904749292288,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8005074766668032,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t2015 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done))) .done)
def c2029 : Cut := ⟨2029,[(73100456770960552,73689976583629588),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9252986266852483),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2029 : AnnotatedLeaf := [⟨⟨20834997589964032,[9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20476364728712448,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16390282965947904,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14355948753303552,[4, 0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t2029 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done)))
def cuts : List Cut := [c27920,c30160,c31977,c34406,c890,c1398,c2015,c2029]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27920,t27920,c27920.box),(f30160,t30160,c30160.box),(f31977,t31977,c31977.box),(f34406,t34406,c34406.box),(f890,t890,c890.box),(f1398,t1398,c1398.box),(f2015,t2015,c2015.box),(f2029,t2029,c2029.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27920 : FifthStrict.CornerKernel.rawCheck f27920 t27920 c27920.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27920 : StrictCut c27920 := physical c27920 f27920 t27920 check27920
theorem check30160 : FifthStrict.CornerKernel.rawCheck f30160 t30160 c30160.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30160 : StrictCut c30160 := physical c30160 f30160 t30160 check30160
theorem check31977 : FifthStrict.CornerKernel.rawCheck f31977 t31977 c31977.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31977 : StrictCut c31977 := physical c31977 f31977 t31977 check31977
theorem check34406 : FifthStrict.CornerKernel.rawCheck f34406 t34406 c34406.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34406 : StrictCut c34406 := physical c34406 f34406 t34406 check34406
theorem check890 : FifthStrict.CornerKernel.rawCheck f890 t890 c890.box = true := check_of_batch batchCheckOK 4 rfl
theorem area890 : StrictCut c890 := physical c890 f890 t890 check890
theorem check1398 : FifthStrict.CornerKernel.rawCheck f1398 t1398 c1398.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1398 : StrictCut c1398 := physical c1398 f1398 t1398 check1398
theorem check2015 : FifthStrict.CornerKernel.rawCheck f2015 t2015 c2015.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2015 : StrictCut c2015 := physical c2015 f2015 t2015 check2015
theorem check2029 : FifthStrict.CornerKernel.rawCheck f2029 t2029 c2029.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2029 : StrictCut c2029 := physical c2029 f2029 t2029 check2029
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27920
  · exact area30160
  · exact area31977
  · exact area34406
  · exact area890
  · exact area1398
  · exact area2015
  · exact area2029
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0212
