import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0939
def c19229 : Cut := ⟨19229,[(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f19229 : AnnotatedLeaf := [⟨⟨14440698890579216,[0, 9, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩,⟨⟨15562138432350892,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31191313053241586,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10863443661756241,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19229 : CornerProof.Search := (.branch (1,3) (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,0) (.branch (1,2) .done .done) .done) .done) .done)) .done)
def c19332 : Cut := ⟨19332,[(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19332 : AnnotatedLeaf := [⟨⟨2074074799948206,[0, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨31585935786886016,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14054528683247752,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24343054767845960,[9, 7, 10, 1, 5]⟩,.terminal⟩]
def t19332 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) (.branch (0,1) (.branch (2,0) .done .done) .done) .done))))
def c20094 : Cut := ⟨20094,[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f20094 : AnnotatedLeaf := [⟨⟨596923234915826,[0, 7, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49977756607279315,[0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3241447453871987,[4, 8, 10, 1, 6]⟩,.terminal⟩,⟨⟨18241466741860805,[4, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20094 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (0,0) .done (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)) .done))
def c20201 : Cut := ⟨20201,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f20201 : AnnotatedLeaf := [⟨⟨17736318598372019,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2916095962874738,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨48084435951978330,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3320743524702848,[0, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t20201 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done)))) .done)
def c20336 : Cut := ⟨20336,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f20336 : AnnotatedLeaf := [⟨⟨15612302839649870,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26298380336561454,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10883293151013086,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19263617710703523,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20336 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done .done))))))
def c20556 : Cut := ⟨20556,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20556 : AnnotatedLeaf := [⟨⟨12542899661715828,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20937218382629183,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9498883382967664,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29078592610615259,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20556 : CornerProof.Search := (.branch (2,0) .done (.branch (2,1) (.branch (1,0) (.branch (1,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done) .done))
def c20569 : Cut := ⟨20569,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20569 : AnnotatedLeaf := [⟨⟨14273553735160868,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19572078472554165,[0, 6, 2, 7, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨15862632506604701,[0, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22349329323608200,[0, 6, 2, 7, 1, 3, 5]⟩,(.rotate 5 .terminal)⟩]
def t20569 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) .done) (.branch (0,0) .done .done)) .done) .done)
def c20740 : Cut := ⟨20740,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-5439393586742557,-4759469388399738),(-9687242798473938,-8610882487532389),(-7819128280942427,-7479166181771017),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-1614540466412324)]⟩
def f20740 : AnnotatedLeaf := [⟨⟨33462251435960901,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4735731148951047,[6, 2, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3935921182570821,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨29923690270445165,[6, 2, 7, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20740 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done) .done))
def cuts : List Cut := [c19229,c19332,c20094,c20201,c20336,c20556,c20569,c20740]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19229,t19229,c19229.box),(f19332,t19332,c19332.box),(f20094,t20094,c20094.box),(f20201,t20201,c20201.box),(f20336,t20336,c20336.box),(f20556,t20556,c20556.box),(f20569,t20569,c20569.box),(f20740,t20740,c20740.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19229 : FifthStrict.CornerKernel.rawCheck f19229 t19229 c19229.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19229 : StrictCut c19229 := physical c19229 f19229 t19229 check19229
theorem check19332 : FifthStrict.CornerKernel.rawCheck f19332 t19332 c19332.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19332 : StrictCut c19332 := physical c19332 f19332 t19332 check19332
theorem check20094 : FifthStrict.CornerKernel.rawCheck f20094 t20094 c20094.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20094 : StrictCut c20094 := physical c20094 f20094 t20094 check20094
theorem check20201 : FifthStrict.CornerKernel.rawCheck f20201 t20201 c20201.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20201 : StrictCut c20201 := physical c20201 f20201 t20201 check20201
theorem check20336 : FifthStrict.CornerKernel.rawCheck f20336 t20336 c20336.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20336 : StrictCut c20336 := physical c20336 f20336 t20336 check20336
theorem check20556 : FifthStrict.CornerKernel.rawCheck f20556 t20556 c20556.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20556 : StrictCut c20556 := physical c20556 f20556 t20556 check20556
theorem check20569 : FifthStrict.CornerKernel.rawCheck f20569 t20569 c20569.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20569 : StrictCut c20569 := physical c20569 f20569 t20569 check20569
theorem check20740 : FifthStrict.CornerKernel.rawCheck f20740 t20740 c20740.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20740 : StrictCut c20740 := physical c20740 f20740 t20740 check20740
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19229
  · exact area19332
  · exact area20094
  · exact area20201
  · exact area20336
  · exact area20556
  · exact area20569
  · exact area20740
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0939
