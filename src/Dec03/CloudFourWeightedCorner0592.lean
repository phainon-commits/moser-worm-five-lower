import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0592
def c28881 : Cut := ⟨28881,[(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-2152720621883098,-1076360310941549),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(4305441243766194,6458161865649291)]⟩
def f28881 : AnnotatedLeaf := [⟨⟨25052175520671303,[10, 0, 6, 7, 1, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨7871144847631355,[4, 0, 2, 1, 9, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨5384640912143213,[2, 1, 9, 10, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26570975007440470,[2, 1, 8, 4, 11, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨7178657750041594,[6, 7, 1, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩]
def t28881 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)
def c28905 : Cut := ⟨28905,[(70742377520284405,75458536021636699),(339563412097365133,367860363105478894),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-10763603109415486,-8610882487532389)]⟩
def f28905 : AnnotatedLeaf := [⟨⟨15888133128562104,[0, 11, 2, 9, 3, 4]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8908516532729754,[0, 11, 2, 9, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21161672116669071,[0, 11, 2, 9, 3, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25977482892302912,[0, 11, 2, 9, 1, 4, 10]⟩,(.cut 2 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨121789367664091,[0, 11, 6, 7, 1, 4, 10]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩]
def t28905 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done .done)))
def c28984 : Cut := ⟨28984,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28984 : AnnotatedLeaf := [⟨⟨7646839501339262,[0, 9, 2, 3, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11519929272155178,[2, 10, 3, 1, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13206510110840453,[2, 10, 3, 1, 7, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨19782012940521710,[0, 9, 5, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨19902302213071331,[5, 10, 11, 4, 12, 0]⟩,.terminal⟩]
def t28984 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
def c29082 : Cut := ⟨29082,[(61310060517579817,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f29082 : AnnotatedLeaf := [⟨⟨16288624592362132,[0, 9, 8, 2, 1, 3, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11062203210805398,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6880772874387126,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11640547403923440,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26185445956449838,[2, 10, 1, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t29082 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
def c29119 : Cut := ⟨29119,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f29119 : AnnotatedLeaf := [⟨⟨12438920108734614,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨1132965296920265,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37837371830921242,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨6699257056998528,[4, 7, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13949079744353285,[0, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29119 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)
def c29130 : Cut := ⟨29130,[(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,28296951008113761),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f29130 : AnnotatedLeaf := [⟨⟨924418226076874,[0, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1018056420917177,[0, 8, 1, 11, 4, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14330497018346061,[0, 8, 5, 3, 1, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35080668205563826,[4, 0, 2, 1]⟩,.terminal⟩,⟨⟨20703954167023995,[4, 0, 2, 3, 1]⟩,.terminal⟩]
def t29130 : CornerProof.Search := (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done))
def c29460 : Cut := ⟨29460,[(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f29460 : AnnotatedLeaf := [⟨⟨31557707080334698,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨6754754158546380,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨1492057831265723,[4, 0, 8, 3, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨17281247132567552,[0, 8, 10, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14971827835213581,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t29460 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done)
def c29475 : Cut := ⟨29475,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8839014578456656,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-4079545190056918,-3399620991714099),(-538180155470775,0)]⟩
def f29475 : AnnotatedLeaf := [⟨⟨12822991492908926,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5883941167771724,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17799891482769574,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24728990293882168,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10821779600595540,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t29475 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c28881,c28905,c28984,c29082,c29119,c29130,c29460,c29475]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28881,t28881,c28881.box),(f28905,t28905,c28905.box),(f28984,t28984,c28984.box),(f29082,t29082,c29082.box),(f29119,t29119,c29119.box),(f29130,t29130,c29130.box),(f29460,t29460,c29460.box),(f29475,t29475,c29475.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28881 : FifthStrict.CornerKernel.rawCheck f28881 t28881 c28881.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28881 : StrictCut c28881 := physical c28881 f28881 t28881 check28881
theorem check28905 : FifthStrict.CornerKernel.rawCheck f28905 t28905 c28905.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28905 : StrictCut c28905 := physical c28905 f28905 t28905 check28905
theorem check28984 : FifthStrict.CornerKernel.rawCheck f28984 t28984 c28984.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28984 : StrictCut c28984 := physical c28984 f28984 t28984 check28984
theorem check29082 : FifthStrict.CornerKernel.rawCheck f29082 t29082 c29082.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29082 : StrictCut c29082 := physical c29082 f29082 t29082 check29082
theorem check29119 : FifthStrict.CornerKernel.rawCheck f29119 t29119 c29119.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29119 : StrictCut c29119 := physical c29119 f29119 t29119 check29119
theorem check29130 : FifthStrict.CornerKernel.rawCheck f29130 t29130 c29130.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29130 : StrictCut c29130 := physical c29130 f29130 t29130 check29130
theorem check29460 : FifthStrict.CornerKernel.rawCheck f29460 t29460 c29460.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29460 : StrictCut c29460 := physical c29460 f29460 t29460 check29460
theorem check29475 : FifthStrict.CornerKernel.rawCheck f29475 t29475 c29475.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29475 : StrictCut c29475 := physical c29475 f29475 t29475 check29475
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28881
  · exact area28905
  · exact area28984
  · exact area29082
  · exact area29119
  · exact area29130
  · exact area29460
  · exact area29475
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0592
