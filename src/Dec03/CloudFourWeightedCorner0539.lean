import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0539
def c20746 : Cut := ⟨20746,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f20746 : AnnotatedLeaf := [⟨⟨6443462404695930,[4, 5, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2072209879430985,[4, 0, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨5778528041396046,[4, 9, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨57763393712404974,[6, 7, 1, 8, 4, 9]⟩,(.rotate 1 .terminal)⟩]
def t20746 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)
def c20756 : Cut := ⟨20756,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,0),(-8610882487532389,-426545648483454),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20756 : AnnotatedLeaf := [⟨⟨8243275915746692,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26665037405430512,[0, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27784222769487900,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9365057947262831,[0, 6, 2, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩]
def t20756 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)
def c20777 : Cut := ⟨20777,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f20777 : AnnotatedLeaf := [⟨⟨19219948358758342,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31807101687449405,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3103612808933924,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17926931182786263,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t20777 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (2,3) .done .done)) .done)
def c20796 : Cut := ⟨20796,[(0,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20796 : AnnotatedLeaf := [⟨⟨14412380328179904,[9, 6, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨7004831414504049,[8, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24869042154230225,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25771340141013755,[9, 6, 10, 1, 7, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t20796 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (2,0) .done .done)) .done)
def c20830 : Cut := ⟨20830,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(0,7074237752028440),(-4759469388399738,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f20830 : AnnotatedLeaf := [⟨⟨20492359224563395,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18921083866993701,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5999409066704268,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26644741879666571,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20830 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def c20934 : Cut := ⟨20934,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(8159090380113834,10878787173485113),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f20934 : AnnotatedLeaf := [⟨⟨20502492519395268,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2747857835122165,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29608414559972377,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19198829123438124,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20934 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))
def c20937 : Cut := ⟨20937,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,10611356628042660),(0,1359848396685639),(-8535410084113004,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f20937 : AnnotatedLeaf := [⟨⟨44666499775342837,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨4890577081873437,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16995612432349521,[0, 6, 2, 7, 1, 3, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5504904748362138,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t20937 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done)
def c20941 : Cut := ⟨20941,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f20941 : AnnotatedLeaf := [⟨⟨1944496152679666,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28161155827727519,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13248213083101934,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28703728974418815,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t20941 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def cuts : List Cut := [c20746,c20756,c20777,c20796,c20830,c20934,c20937,c20941]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20746,t20746,c20746.box),(f20756,t20756,c20756.box),(f20777,t20777,c20777.box),(f20796,t20796,c20796.box),(f20830,t20830,c20830.box),(f20934,t20934,c20934.box),(f20937,t20937,c20937.box),(f20941,t20941,c20941.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20746 : FifthStrict.CornerKernel.rawCheck f20746 t20746 c20746.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20746 : StrictCut c20746 := physical c20746 f20746 t20746 check20746
theorem check20756 : FifthStrict.CornerKernel.rawCheck f20756 t20756 c20756.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20756 : StrictCut c20756 := physical c20756 f20756 t20756 check20756
theorem check20777 : FifthStrict.CornerKernel.rawCheck f20777 t20777 c20777.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20777 : StrictCut c20777 := physical c20777 f20777 t20777 check20777
theorem check20796 : FifthStrict.CornerKernel.rawCheck f20796 t20796 c20796.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20796 : StrictCut c20796 := physical c20796 f20796 t20796 check20796
theorem check20830 : FifthStrict.CornerKernel.rawCheck f20830 t20830 c20830.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20830 : StrictCut c20830 := physical c20830 f20830 t20830 check20830
theorem check20934 : FifthStrict.CornerKernel.rawCheck f20934 t20934 c20934.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20934 : StrictCut c20934 := physical c20934 f20934 t20934 check20934
theorem check20937 : FifthStrict.CornerKernel.rawCheck f20937 t20937 c20937.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20937 : StrictCut c20937 := physical c20937 f20937 t20937 check20937
theorem check20941 : FifthStrict.CornerKernel.rawCheck f20941 t20941 c20941.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20941 : StrictCut c20941 := physical c20941 f20941 t20941 check20941
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20746
  · exact area20756
  · exact area20777
  · exact area20796
  · exact area20830
  · exact area20934
  · exact area20937
  · exact area20941
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0539
