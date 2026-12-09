import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0321
def c11936 : Cut := ⟨11936,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f11936 : AnnotatedLeaf := [⟨⟨31440452184627721,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨8106620345978425,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8949891922260221,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨23560629585061567,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t11936 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done .done))
def c11949 : Cut := ⟨11949,[(61310060517579817,63668139768255964),(208690013684838987,209132153544340764),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1076360310941549)]⟩
def f11949 : AnnotatedLeaf := [⟨⟨9714518605715407,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17897043404264544,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5457386146343658,[0, 9, 2, 10, 3, 11, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38988645881604325,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11949 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c11996 : Cut := ⟨11996,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f11996 : AnnotatedLeaf := [⟨⟨17308015248997197,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨4488336027513411,[2, 7, 10, 1, 11, 8, 5, 0]⟩,(.rotate 7 .terminal)⟩,⟨⟨9651982928040951,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40609259833376375,[0, 9, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t11996 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c12261 : Cut := ⟨12261,[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-1002478939198520)]⟩
def f12261 : AnnotatedLeaf := [⟨⟨22197045664475159,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14551091758612576,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24256663621403587,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11052792993436613,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12261 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c12330 : Cut := ⟨12330,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f12330 : AnnotatedLeaf := [⟨⟨17351128082792495,[4, 0, 6, 2, 10, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨81767066522395,[6, 2, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨14316702456672423,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40307996431940621,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t12330 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c12373 : Cut := ⟨12373,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f12373 : AnnotatedLeaf := [⟨⟨5476312727393453,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨20308078917398016,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31875097322853821,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14398105070282644,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12373 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done .done) .done)
def c12474 : Cut := ⟨12474,[(0,4716158501352293),(382008838609535774,396157314113592655),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(921439366063764,8250069938058153),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12474 : AnnotatedLeaf := [⟨⟨21475489546841227,[0, 2, 12, 9, 7, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4696382802689944,[0, 6, 12, 3, 4]⟩,.terminal⟩,⟨⟨15300251015542754,[0, 6, 12, 1, 4]⟩,.terminal⟩,⟨⟨30585470672854009,[0, 6, 12, 9, 8, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t12474 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c12478 : Cut := ⟨12478,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-15069044353181680),(0,5439393586742556),(-4305441243766195,0)]⟩
def f12478 : AnnotatedLeaf := [⟨⟨9198493855084311,[0, 9, 5, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19214505253005399,[5, 10, 1, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34172862281315031,[0, 9, 5, 1, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9471732648523193,[0, 9, 5, 11, 12]⟩,.terminal⟩]
def t12478 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def cuts : List Cut := [c11936,c11949,c11996,c12261,c12330,c12373,c12474,c12478]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11936,t11936,c11936.box),(f11949,t11949,c11949.box),(f11996,t11996,c11996.box),(f12261,t12261,c12261.box),(f12330,t12330,c12330.box),(f12373,t12373,c12373.box),(f12474,t12474,c12474.box),(f12478,t12478,c12478.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11936 : FifthStrict.CornerKernel.rawCheck f11936 t11936 c11936.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11936 : StrictCut c11936 := physical c11936 f11936 t11936 check11936
theorem check11949 : FifthStrict.CornerKernel.rawCheck f11949 t11949 c11949.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11949 : StrictCut c11949 := physical c11949 f11949 t11949 check11949
theorem check11996 : FifthStrict.CornerKernel.rawCheck f11996 t11996 c11996.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11996 : StrictCut c11996 := physical c11996 f11996 t11996 check11996
theorem check12261 : FifthStrict.CornerKernel.rawCheck f12261 t12261 c12261.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12261 : StrictCut c12261 := physical c12261 f12261 t12261 check12261
theorem check12330 : FifthStrict.CornerKernel.rawCheck f12330 t12330 c12330.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12330 : StrictCut c12330 := physical c12330 f12330 t12330 check12330
theorem check12373 : FifthStrict.CornerKernel.rawCheck f12373 t12373 c12373.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12373 : StrictCut c12373 := physical c12373 f12373 t12373 check12373
theorem check12474 : FifthStrict.CornerKernel.rawCheck f12474 t12474 c12474.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12474 : StrictCut c12474 := physical c12474 f12474 t12474 check12474
theorem check12478 : FifthStrict.CornerKernel.rawCheck f12478 t12478 c12478.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12478 : StrictCut c12478 := physical c12478 f12478 t12478 check12478
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11936
  · exact area11949
  · exact area11996
  · exact area12261
  · exact area12330
  · exact area12373
  · exact area12474
  · exact area12478
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0321
