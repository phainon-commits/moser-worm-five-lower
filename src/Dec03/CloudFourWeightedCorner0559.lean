import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0559
def c32712 : Cut := ⟨32712,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f32712 : AnnotatedLeaf := [⟨⟨2724632017986935,[2, 8, 3, 4, 0, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32456749248346925,[2, 8, 10, 11, 6, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 11 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨31366772718263188,[2, 8, 10, 3, 6, 12, 0, 9, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5509440053330885,[0, 9, 7, 2, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t32712 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)
def c32824 : Cut := ⟨32824,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-3767261088295421,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3269462729099440),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f32824 : AnnotatedLeaf := [⟨⟨30091491252118343,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24788473430203387,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2806315716761112,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨14371313638845092,[2, 7, 1, 11, 8, 4, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t32824 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (0,3) .done .done) .done))
def c33181 : Cut := ⟨33181,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,14148475504056880),(0,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33181 : AnnotatedLeaf := [⟨⟨28641185360694497,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨11536812510553452,[2, 1, 4, 5, 0, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8718476148761248,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨23161120017918736,[2, 7, 1, 8, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t33181 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c33198 : Cut := ⟨33198,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33198 : AnnotatedLeaf := [⟨⟨24838780461911306,[0, 9, 2, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29929312750463444,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4583953567914027,[0, 9, 2, 7, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12705547257639157,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33198 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,0) .done .done)))
def c33266 : Cut := ⟨33266,[(63668139768255964,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f33266 : AnnotatedLeaf := [⟨⟨41206252100064213,[0, 2, 10, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10767667662122382,[0, 9, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨205499971572856,[0, 9, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19878174304168483,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t33266 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c33400 : Cut := ⟨33400,[(61310060517579817,63668139768255964),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-6799241983428197,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f33400 : AnnotatedLeaf := [⟨⟨1865417264813266,[0, 9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨5346226282839427,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨30306846120141459,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34539104370133783,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33400 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done))
def c33426 : Cut := ⟨33426,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-8159090380113836,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33426 : AnnotatedLeaf := [⟨⟨20303523992460166,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7850456672187045,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33783596854475462,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10120016518805261,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33426 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
def c33577 : Cut := ⟨33577,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33577 : AnnotatedLeaf := [⟨⟨9834614197166772,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29935378300428493,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23677327146836367,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8610274393496302,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33577 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) .done .done)))
def cuts : List Cut := [c32712,c32824,c33181,c33198,c33266,c33400,c33426,c33577]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32712,t32712,c32712.box),(f32824,t32824,c32824.box),(f33181,t33181,c33181.box),(f33198,t33198,c33198.box),(f33266,t33266,c33266.box),(f33400,t33400,c33400.box),(f33426,t33426,c33426.box),(f33577,t33577,c33577.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32712 : FifthStrict.CornerKernel.rawCheck f32712 t32712 c32712.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32712 : StrictCut c32712 := physical c32712 f32712 t32712 check32712
theorem check32824 : FifthStrict.CornerKernel.rawCheck f32824 t32824 c32824.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32824 : StrictCut c32824 := physical c32824 f32824 t32824 check32824
theorem check33181 : FifthStrict.CornerKernel.rawCheck f33181 t33181 c33181.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33181 : StrictCut c33181 := physical c33181 f33181 t33181 check33181
theorem check33198 : FifthStrict.CornerKernel.rawCheck f33198 t33198 c33198.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33198 : StrictCut c33198 := physical c33198 f33198 t33198 check33198
theorem check33266 : FifthStrict.CornerKernel.rawCheck f33266 t33266 c33266.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33266 : StrictCut c33266 := physical c33266 f33266 t33266 check33266
theorem check33400 : FifthStrict.CornerKernel.rawCheck f33400 t33400 c33400.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33400 : StrictCut c33400 := physical c33400 f33400 t33400 check33400
theorem check33426 : FifthStrict.CornerKernel.rawCheck f33426 t33426 c33426.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33426 : StrictCut c33426 := physical c33426 f33426 t33426 check33426
theorem check33577 : FifthStrict.CornerKernel.rawCheck f33577 t33577 c33577.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33577 : StrictCut c33577 := physical c33577 f33577 t33577 check33577
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32712
  · exact area32824
  · exact area33181
  · exact area33198
  · exact area33266
  · exact area33400
  · exact area33426
  · exact area33577
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0559
