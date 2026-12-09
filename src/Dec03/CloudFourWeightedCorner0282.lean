import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0282
def c20546 : Cut := ⟨20546,[(64847179393594037,66026219018932111),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-6458161865649292),(10878787173485113,11558711371827932),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20546 : AnnotatedLeaf := [⟨⟨30199265171355995,[0, 6, 2, 7, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4638033085053821,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨37220295781518118,[0, 9, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20546 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c20553 : Cut := ⟨20553,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f20553 : AnnotatedLeaf := [⟨⟨7406750587591508,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34071377552966380,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨30579465897370046,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20553 : CornerProof.Search := (.branch (0,1) .done (.branch (2,0) .done .done))
def c20745 : Cut := ⟨20745,[(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f20745 : AnnotatedLeaf := [⟨⟨24466658858179568,[4, 9, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨9274961671306230,[4, 9, 6, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨38315973508442136,[6, 7, 10, 1, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t20745 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c20790 : Cut := ⟨20790,[(0,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-9518938776799475,-8839014578456656),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f20790 : AnnotatedLeaf := [⟨⟨15535759155979923,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36492394033783378,[9, 6, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20029440848164633,[8, 0, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t20790 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c20817 : Cut := ⟨20817,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-4305441243766195,0),(-10878787173485114,-2719696793371279),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]⟩
def f20817 : AnnotatedLeaf := [⟨⟨63494893437109760,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5670857566771941,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2891843034046234,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20817 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done .done) .done)
def c20831 : Cut := ⟨20831,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-5439393586742557,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20831 : AnnotatedLeaf := [⟨⟨7983335711302241,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14477780521104668,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨49596477805521026,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20831 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c20919 : Cut := ⟨20919,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20919 : AnnotatedLeaf := [⟨⟨7064201532665142,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨52720237504739747,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12273155000523045,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t20919 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c20954 : Cut := ⟨20954,[(56593902016227524,58951981266903670),(339563412097365133,353711887601422013),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-10878787173485114,0),(4305441243766194,6458161865649291)]⟩
def f20954 : AnnotatedLeaf := [⟨⟨25116052488115699,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22869489748307533,[2, 7, 12, 1, 9, 4, 11, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨24072051801504703,[2, 7, 1, 8, 4, 11, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t20954 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c20546,c20553,c20745,c20790,c20817,c20831,c20919,c20954]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20546,t20546,c20546.box),(f20553,t20553,c20553.box),(f20745,t20745,c20745.box),(f20790,t20790,c20790.box),(f20817,t20817,c20817.box),(f20831,t20831,c20831.box),(f20919,t20919,c20919.box),(f20954,t20954,c20954.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20546 : FifthStrict.CornerKernel.rawCheck f20546 t20546 c20546.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20546 : StrictCut c20546 := physical c20546 f20546 t20546 check20546
theorem check20553 : FifthStrict.CornerKernel.rawCheck f20553 t20553 c20553.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20553 : StrictCut c20553 := physical c20553 f20553 t20553 check20553
theorem check20745 : FifthStrict.CornerKernel.rawCheck f20745 t20745 c20745.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20745 : StrictCut c20745 := physical c20745 f20745 t20745 check20745
theorem check20790 : FifthStrict.CornerKernel.rawCheck f20790 t20790 c20790.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20790 : StrictCut c20790 := physical c20790 f20790 t20790 check20790
theorem check20817 : FifthStrict.CornerKernel.rawCheck f20817 t20817 c20817.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20817 : StrictCut c20817 := physical c20817 f20817 t20817 check20817
theorem check20831 : FifthStrict.CornerKernel.rawCheck f20831 t20831 c20831.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20831 : StrictCut c20831 := physical c20831 f20831 t20831 check20831
theorem check20919 : FifthStrict.CornerKernel.rawCheck f20919 t20919 c20919.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20919 : StrictCut c20919 := physical c20919 f20919 t20919 check20919
theorem check20954 : FifthStrict.CornerKernel.rawCheck f20954 t20954 c20954.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20954 : StrictCut c20954 := physical c20954 f20954 t20954 check20954
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20546
  · exact area20553
  · exact area20745
  · exact area20790
  · exact area20817
  · exact area20831
  · exact area20919
  · exact area20954
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0282
