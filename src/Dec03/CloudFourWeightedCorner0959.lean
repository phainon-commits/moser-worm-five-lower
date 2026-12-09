import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0959
def c31778 : Cut := ⟨31778,[(71331897332953441,71921417145622478),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f31778 : AnnotatedLeaf := [⟨⟨5922087161018711,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨23844119436216711,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨8278320550146286,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13633003157280260,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20380063733265965,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31778 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done))) .done)
def c31850 : Cut := ⟨31850,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31850 : AnnotatedLeaf := [⟨⟨20302967460210309,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15034743007899329,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13893687802622405,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6121103396401137,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16705092370794753,[0, 9, 6, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t31850 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))))
def c32099 : Cut := ⟨32099,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195)]⟩
def f32099 : AnnotatedLeaf := [⟨⟨15025680510409538,[0, 9, 5, 6, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19479464268609633,[0, 9, 2, 10, 1, 7, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1666851900116403,[8, 5, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8540017582250958,[0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27345579776541402,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32099 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (2,1) .done (.branch (0,0) .done .done)) (.branch (2,1) .done (.branch (2,3) .done .done))))
def c32640 : Cut := ⟨32640,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(9687242798473936,10763603109415485),(14958332363542030,16318180760227669),(10763603109415485,11839963420357033),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f32640 : AnnotatedLeaf := [⟨⟨3632028151606243,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17433168697374754,[0, 9, 2, 5, 3, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10208017874450413,[0, 9, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17770527580853555,[0, 9, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨23013851733642969,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32640 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done))) .done) .done)
def c32818 : Cut := ⟨32818,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f32818 : AnnotatedLeaf := [⟨⟨32382736187704732,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4664310764881508,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10511540900181147,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21033323346213148,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3465682838947399,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32818 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (1,2) (.branch (1,0) .done .done) .done) .done))))
def c33018 : Cut := ⟨33018,[(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33018 : AnnotatedLeaf := [⟨⟨21728990900855231,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6405032144240464,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11130109073509845,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15820060880047093,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16973401039275300,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33018 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))) .done))
def c33078 : Cut := ⟨33078,[(61310060517579817,62489100142917890),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33078 : AnnotatedLeaf := [⟨⟨4740211176264745,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨116554959563089,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35979702018516296,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10909971228406588,[2, 10, 1, 4, 5, 12, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20311154655177215,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33078 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done) .done))
def c33148 : Cut := ⟨33148,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33148 : AnnotatedLeaf := [⟨⟨14424048052345762,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4116428558228802,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29270634126389909,[0, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3666036673527202,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20580446627436259,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33148 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,1) (.branch (2,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)) .done)
def cuts : List Cut := [c31778,c31850,c32099,c32640,c32818,c33018,c33078,c33148]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31778,t31778,c31778.box),(f31850,t31850,c31850.box),(f32099,t32099,c32099.box),(f32640,t32640,c32640.box),(f32818,t32818,c32818.box),(f33018,t33018,c33018.box),(f33078,t33078,c33078.box),(f33148,t33148,c33148.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31778 : FifthStrict.CornerKernel.rawCheck f31778 t31778 c31778.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31778 : StrictCut c31778 := physical c31778 f31778 t31778 check31778
theorem check31850 : FifthStrict.CornerKernel.rawCheck f31850 t31850 c31850.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31850 : StrictCut c31850 := physical c31850 f31850 t31850 check31850
theorem check32099 : FifthStrict.CornerKernel.rawCheck f32099 t32099 c32099.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32099 : StrictCut c32099 := physical c32099 f32099 t32099 check32099
theorem check32640 : FifthStrict.CornerKernel.rawCheck f32640 t32640 c32640.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32640 : StrictCut c32640 := physical c32640 f32640 t32640 check32640
theorem check32818 : FifthStrict.CornerKernel.rawCheck f32818 t32818 c32818.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32818 : StrictCut c32818 := physical c32818 f32818 t32818 check32818
theorem check33018 : FifthStrict.CornerKernel.rawCheck f33018 t33018 c33018.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33018 : StrictCut c33018 := physical c33018 f33018 t33018 check33018
theorem check33078 : FifthStrict.CornerKernel.rawCheck f33078 t33078 c33078.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33078 : StrictCut c33078 := physical c33078 f33078 t33078 check33078
theorem check33148 : FifthStrict.CornerKernel.rawCheck f33148 t33148 c33148.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33148 : StrictCut c33148 := physical c33148 f33148 t33148 check33148
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31778
  · exact area31850
  · exact area32099
  · exact area32640
  · exact area32818
  · exact area33018
  · exact area33078
  · exact area33148
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0959
