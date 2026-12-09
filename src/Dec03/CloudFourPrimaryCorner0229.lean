import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0229
def c1106 : Cut := ⟨1106,[(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(3399620991714097,4079545190056917),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-807270233206162,-538180155470775)]⟩
def f1106 : AnnotatedLeaf := [⟨⟨16226873400810496,[2, 1, 4, 5, 12, 0]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨34711731230078464,[12, 0, 9, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨7275991889526016,[12, 0, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6479839507268352,[12, 0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7363158010244608,[12, 0, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t1106 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (2,1) (.branch (1,3) (.branch (2,0) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done) .done) .done))
def c2259 : Cut := ⟨2259,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,7958517471031995),(2719696793371278,3059658892542687),(-10225422953944712,-9687242798473938),(-1699810495857050,-1359848396685640),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f2259 : AnnotatedLeaf := [⟨⟨27953909886422016,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12193980385761024,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨14485598375237888,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13782962943298560,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨3641142447208448,[6, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t2259 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) (.branch (2,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done))))
def c2263 : Cut := ⟨2263,[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]⟩
def f2263 : AnnotatedLeaf := [⟨⟨13713029580602624,[6, 2, 7, 10, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4500644448417024,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨26791183585238016,[2, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13562323537865216,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13490412885805056,[8, 4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩]
def t2263 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done))) .done)
def c2290 : Cut := ⟨2290,[(62489100142917890,63668139768255964),(339563412097365133,343100530973379353),(1768559438007110,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f2290 : AnnotatedLeaf := [⟨⟨25885472615352832,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨17818171608173824,[0, 2, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13250957033875200,[12, 0, 9, 2, 10, 3, 1, 8, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10623199104127488,[4, 0, 6, 2, 7, 10, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4479793676398592,[2, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t2290 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (0,1) (.branch (2,1) (.branch (1,1) .done .done) .done) .done) .done)) .done))
def c378 : Cut := ⟨378,[(63078619955586927,63668139768255964),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-2959990855089260,-2690900777353873)]⟩
def f378 : AnnotatedLeaf := [⟨⟨1904981651407616,[4, 0, 2, 5, 10, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46121760175867904,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10233556143774720,[7, 0, 9, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨2695631390729984,[10, 1, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10079160629769472,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨1022504046378240,[4, 0, 9, 8, 5, 10, 1]⟩,.terminal⟩]
def t378 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) (.branch (2,3) (.branch (2,0) (.branch (0,1) .done .done) .done) .done) .done))))
def c484 : Cut := ⟨484,[(63668139768255964,66026219018932111),(155633230544625685,157401789982632795),(7074237752028440,8842797190035550),(-20737688049455998,-20397725950284588),(-11839963420357035,-10763603109415486),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]⟩
def f484 : AnnotatedLeaf := [⟨⟨34345510249179136,[4, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨5213696667844608,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨11435031779533824,[4, 8, 10, 1, 6]⟩,.terminal⟩,⟨⟨3873252907227136,[4, 8, 1, 11, 6]⟩,.terminal⟩,⟨⟨695744100123392,[2, 1, 11, 6, 12, 4]⟩,.terminal⟩,⟨⟨16494358334019840,[4, 8, 5, 1, 6]⟩,.terminal⟩]
def t484 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (2,3) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) (.branch (1,3) .done .done))) .done)) .done)
def c873 : Cut := ⟨873,[(60131020892241743,60720540704910780),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2825445816221567,-2690900777353873),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f873 : AnnotatedLeaf := [⟨⟨35746944840755968,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20931826898592000,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5684497741644544,[12, 0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3382805605820928,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨3317471306435584,[6, 2, 1, 4, 5, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2994047644678912,[12, 0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t873 : CornerProof.Search := (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)))) .done)
def c900 : Cut := ⟨900,[(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-8839014578456656,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2379734694199870),(-538180155470775,0)]⟩
def f900 : AnnotatedLeaf := [⟨⟨12671569794572288,[6, 2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25141086823392768,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5032401222173440,[1, 11, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1760263483799040,[10, 1, 11, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15236808486251008,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12215464227739392,[10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t900 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) .done .done))) .done)) .done))
def cuts : List Cut := [c1106,c2259,c2263,c2290,c378,c484,c873,c900]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1106,t1106,c1106.box),(f2259,t2259,c2259.box),(f2263,t2263,c2263.box),(f2290,t2290,c2290.box),(f378,t378,c378.box),(f484,t484,c484.box),(f873,t873,c873.box),(f900,t900,c900.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1106 : FifthStrict.CornerKernel.rawCheck f1106 t1106 c1106.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1106 : StrictCut c1106 := physical c1106 f1106 t1106 check1106
theorem check2259 : FifthStrict.CornerKernel.rawCheck f2259 t2259 c2259.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2259 : StrictCut c2259 := physical c2259 f2259 t2259 check2259
theorem check2263 : FifthStrict.CornerKernel.rawCheck f2263 t2263 c2263.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2263 : StrictCut c2263 := physical c2263 f2263 t2263 check2263
theorem check2290 : FifthStrict.CornerKernel.rawCheck f2290 t2290 c2290.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2290 : StrictCut c2290 := physical c2290 f2290 t2290 check2290
theorem check378 : FifthStrict.CornerKernel.rawCheck f378 t378 c378.box = true := check_of_batch batchCheckOK 4 rfl
theorem area378 : StrictCut c378 := physical c378 f378 t378 check378
theorem check484 : FifthStrict.CornerKernel.rawCheck f484 t484 c484.box = true := check_of_batch batchCheckOK 5 rfl
theorem area484 : StrictCut c484 := physical c484 f484 t484 check484
theorem check873 : FifthStrict.CornerKernel.rawCheck f873 t873 c873.box = true := check_of_batch batchCheckOK 6 rfl
theorem area873 : StrictCut c873 := physical c873 f873 t873 check873
theorem check900 : FifthStrict.CornerKernel.rawCheck f900 t900 c900.box = true := check_of_batch batchCheckOK 7 rfl
theorem area900 : StrictCut c900 := physical c900 f900 t900 check900
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1106
  · exact area2259
  · exact area2263
  · exact area2290
  · exact area378
  · exact area484
  · exact area873
  · exact area900
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0229
