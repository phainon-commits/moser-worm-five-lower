import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0025
def c34280 : Cut := ⟨34280,[(60131020892241743,60720540704910780),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f34280 : AnnotatedLeaf := [⟨⟨21129809068742144,[3, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨44228919493512192,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨6698865475673600,[0, 2, 3, 7, 12]⟩,.terminal⟩]
def t34280 : CornerProof.Search := (.branch (0,0) .done .done)
def c237 : Cut := ⟨237,[(56593902016227524,61310060517579817),(28296951008113761,42445426512170641),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-7020648488740940,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4715583701542855),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f237 : AnnotatedLeaf := [⟨⟨22053245845551360,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨7408752991561472,[9, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨25918026227574016,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨16677568973241088,[0, 2, 10, 1, 4]⟩,.terminal⟩]
def t237 : CornerProof.Search := (.branch (0,3) .done .done)
def c480 : Cut := ⟨480,[(61310060517579817,66026219018932111),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-15489760542307467,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-5381801554707744,-4305441243766195)]⟩
def f480 : AnnotatedLeaf := [⟨⟨31158108213027328,[1, 4, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12588325567341568,[10, 1, 11, 4, 0, 9, 2]⟩,(.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8958133063390208,[10, 1, 11, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19353027194168832,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t480 : CornerProof.Search := (.branch (0,3) .done .done)
def c518 : Cut := ⟨518,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-17678029156913310,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(1132742495972465,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]⟩
def f518 : AnnotatedLeaf := [⟨⟨13704937251202816,[7, 0, 2, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨29503155165056768,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4394933286992896,[7, 0, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24454568334675456,[1, 4, 7, 0, 2, 8, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩]
def t518 : CornerProof.Search := (.branch (0,3) .done .done)
def c615 : Cut := ⟨615,[(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-16566422774568034,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12942642767520935),(0,1359848396685639),(-4305441243766195,-1452286220189299)]⟩
def f615 : AnnotatedLeaf := [⟨⟨49339998553204736,[10, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15870380911181568,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨292752582241024,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨6554461991300608,[0, 9, 2, 1, 11]⟩,.terminal⟩]
def t615 : CornerProof.Search := (.branch (2,3) .done .done)
def c1001 : Cut := ⟨1001,[(0,9432317002704587),(318340698841279812,321877817717294032),(14148475504056880,15917034942063990),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(9144608763115678,12800509163281123),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f1001 : AnnotatedLeaf := [⟨⟨29814670798822144,[9, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨34283640228933376,[9, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨231601554326016,[9, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨7727681455846400,[9, 10, 1, 11, 5]⟩,.terminal⟩]
def t1001 : CornerProof.Search := (.branch (1,3) .done .done)
def c1037 : Cut := ⟨1037,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,11711012752946461),(-15314051702125681,-13598483966856393),(14137267604677233,15069044353181679),(-5439393586742557,-2719696793371279),(1113453398624452,2152720621883097)]⟩
def f1037 : AnnotatedLeaf := [⟨⟨6043671382150656,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43546688767270400,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1020262284825088,[2, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21446971603681792,[2, 7, 1, 4, 5]⟩,.terminal⟩]
def t1037 : CornerProof.Search := (.branch (1,3) .done .done)
def c1040 : Cut := ⟨1040,[(0,4716158501352293),(314803579965265592,316572139403272702),(7074237752028440,14148475504056880),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,16185056516970420),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f1040 : AnnotatedLeaf := [⟨⟨6043671382150656,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43546688767270400,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1020262284825088,[2, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21446971603681792,[2, 7, 1, 4, 5]⟩,.terminal⟩]
def t1040 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c34280,c237,c480,c518,c615,c1001,c1037,c1040]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34280,t34280,c34280.box),(f237,t237,c237.box),(f480,t480,c480.box),(f518,t518,c518.box),(f615,t615,c615.box),(f1001,t1001,c1001.box),(f1037,t1037,c1037.box),(f1040,t1040,c1040.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34280 : FifthStrict.CornerKernel.rawCheck f34280 t34280 c34280.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34280 : StrictCut c34280 := physical c34280 f34280 t34280 check34280
theorem check237 : FifthStrict.CornerKernel.rawCheck f237 t237 c237.box = true := check_of_batch batchCheckOK 1 rfl
theorem area237 : StrictCut c237 := physical c237 f237 t237 check237
theorem check480 : FifthStrict.CornerKernel.rawCheck f480 t480 c480.box = true := check_of_batch batchCheckOK 2 rfl
theorem area480 : StrictCut c480 := physical c480 f480 t480 check480
theorem check518 : FifthStrict.CornerKernel.rawCheck f518 t518 c518.box = true := check_of_batch batchCheckOK 3 rfl
theorem area518 : StrictCut c518 := physical c518 f518 t518 check518
theorem check615 : FifthStrict.CornerKernel.rawCheck f615 t615 c615.box = true := check_of_batch batchCheckOK 4 rfl
theorem area615 : StrictCut c615 := physical c615 f615 t615 check615
theorem check1001 : FifthStrict.CornerKernel.rawCheck f1001 t1001 c1001.box = true := check_of_batch batchCheckOK 5 rfl
theorem area1001 : StrictCut c1001 := physical c1001 f1001 t1001 check1001
theorem check1037 : FifthStrict.CornerKernel.rawCheck f1037 t1037 c1037.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1037 : StrictCut c1037 := physical c1037 f1037 t1037 check1037
theorem check1040 : FifthStrict.CornerKernel.rawCheck f1040 t1040 c1040.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1040 : StrictCut c1040 := physical c1040 f1040 t1040 check1040
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34280
  · exact area237
  · exact area480
  · exact area518
  · exact area615
  · exact area1001
  · exact area1037
  · exact area1040
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0025
