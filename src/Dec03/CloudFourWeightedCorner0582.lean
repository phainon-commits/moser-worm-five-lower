import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0582
def c20092 : Cut := ⟨20092,[(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-17678029156913310,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f20092 : AnnotatedLeaf := [⟨⟨9494629751134011,[0, 7, 8, 10, 1, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6934243507154119,[4, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨9086861014620148,[0, 7, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2775792765638676,[8, 5, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43766066999380979,[0, 9, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20092 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def c20139 : Cut := ⟨20139,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20139 : AnnotatedLeaf := [⟨⟨25283520893900901,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7731875676869737,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17244002236815257,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2721181395981241,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19077013834360797,[4, 12, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t20139 : CornerProof.Search := (.branch (1,3) (.branch (1,2) (.branch (0,3) .done .done) .done) .done)
def c20314 : Cut := ⟨20314,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]⟩
def f20314 : AnnotatedLeaf := [⟨⟨31183143122355114,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1186716373282163,[0, 8, 10, 11, 4]⟩,.terminal⟩,⟨⟨1851267823191881,[0, 8, 5, 3, 6, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18807969532005594,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨19028497187093181,[0, 8, 3, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t20314 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (2,3) .done .done) .done))
def c20330 : Cut := ⟨20330,[(56593902016227524,58951981266903670),(311266461089251372,339563412097365133),(0,7074237752028440),(-10878787173485114,-2719696793371279),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20330 : AnnotatedLeaf := [⟨⟨15455455362937889,[0, 6, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5165251983434734,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨2765984646226204,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11435672327446629,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37235229717882478,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t20330 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c20335 : Cut := ⟨20335,[(58951981266903670,60131020892241743),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f20335 : AnnotatedLeaf := [⟨⟨1752567221890105,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6886177135649326,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨18115713018024498,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12097316192812087,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33205820469551918,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20335 : CornerProof.Search := (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c20348 : Cut := ⟨20348,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f20348 : AnnotatedLeaf := [⟨⟨10371684078856926,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6380272860318383,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20951331201758150,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10924209819884215,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23430096077110260,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20348 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))
def c20350 : Cut := ⟨20350,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3767261088295421,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f20350 : AnnotatedLeaf := [⟨⟨1752567221890105,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6886177135649326,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨18115713018024498,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12097316192812087,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33205820469551918,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20350 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,3) .done .done)))
def c20370 : Cut := ⟨20370,[(60131020892241743,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-2690900777353873,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f20370 : AnnotatedLeaf := [⟨⟨481183247105119,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34688349444925897,[2, 10, 1, 11, 3, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17909521131317977,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1127675622132500,[0, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨17850864592446440,[0, 2, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t20370 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)
def cuts : List Cut := [c20092,c20139,c20314,c20330,c20335,c20348,c20350,c20370]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20092,t20092,c20092.box),(f20139,t20139,c20139.box),(f20314,t20314,c20314.box),(f20330,t20330,c20330.box),(f20335,t20335,c20335.box),(f20348,t20348,c20348.box),(f20350,t20350,c20350.box),(f20370,t20370,c20370.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20092 : FifthStrict.CornerKernel.rawCheck f20092 t20092 c20092.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20092 : StrictCut c20092 := physical c20092 f20092 t20092 check20092
theorem check20139 : FifthStrict.CornerKernel.rawCheck f20139 t20139 c20139.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20139 : StrictCut c20139 := physical c20139 f20139 t20139 check20139
theorem check20314 : FifthStrict.CornerKernel.rawCheck f20314 t20314 c20314.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20314 : StrictCut c20314 := physical c20314 f20314 t20314 check20314
theorem check20330 : FifthStrict.CornerKernel.rawCheck f20330 t20330 c20330.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20330 : StrictCut c20330 := physical c20330 f20330 t20330 check20330
theorem check20335 : FifthStrict.CornerKernel.rawCheck f20335 t20335 c20335.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20335 : StrictCut c20335 := physical c20335 f20335 t20335 check20335
theorem check20348 : FifthStrict.CornerKernel.rawCheck f20348 t20348 c20348.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20348 : StrictCut c20348 := physical c20348 f20348 t20348 check20348
theorem check20350 : FifthStrict.CornerKernel.rawCheck f20350 t20350 c20350.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20350 : StrictCut c20350 := physical c20350 f20350 t20350 check20350
theorem check20370 : FifthStrict.CornerKernel.rawCheck f20370 t20370 c20370.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20370 : StrictCut c20370 := physical c20370 f20370 t20370 check20370
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20092
  · exact area20139
  · exact area20314
  · exact area20330
  · exact area20335
  · exact area20348
  · exact area20350
  · exact area20370
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0582
