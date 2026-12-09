import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0178
def c30198 : Cut := ⟨30198,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-5439393586742557,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30198 : AnnotatedLeaf := [⟨⟨3590722937263852,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23142733225763266,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15214924375850712,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15253112594847805,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14856100904202299,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30198 : CornerProof.Search := (.branch (1,0) .done .done)
def c30290 : Cut := ⟨30290,[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30290 : AnnotatedLeaf := [⟨⟨15172233349859783,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16614480722220501,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10708745879247193,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16625296999431158,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12936837087169299,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t30290 : CornerProof.Search := (.branch (1,0) .done .done)
def c30298 : Cut := ⟨30298,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-513999788639466)]⟩
def f30298 : AnnotatedLeaf := [⟨⟨10260489277680110,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17891970279310941,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8369795359934426,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24826537757407855,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10708801363594602,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30298 : CornerProof.Search := (.branch (0,0) .done .done)
def c30300 : Cut := ⟨30300,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30300 : AnnotatedLeaf := [⟨⟨3833642201247821,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5108258245603217,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8360280010526530,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5114605150543672,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49640808430006693,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30300 : CornerProof.Search := (.branch (2,1) .done .done)
def c30306 : Cut := ⟨30306,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30306 : AnnotatedLeaf := [⟨⟨10260489277680110,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17891970279310941,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8369795359934426,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24826537757407855,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10708801363594602,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30306 : CornerProof.Search := (.branch (1,0) .done .done)
def c30376 : Cut := ⟨30376,[(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(0,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30376 : AnnotatedLeaf := [⟨⟨3959072927247237,[0, 6, 2, 7, 10, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨17784572686795457,[0, 9, 6, 2, 7, 10, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13349700511754426,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17426273434143670,[0, 9, 2, 7, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19537974477987143,[0, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30376 : CornerProof.Search := (.branch (0,3) .done .done)
def c30386 : Cut := ⟨30386,[(66026219018932111,70742377520284405),(339563412097365133,360786125353450453),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(-1076360310941549,0)]⟩
def f30386 : AnnotatedLeaf := [⟨⟨10610640617886058,[0, 6, 2, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12624911147678967,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16374248413860611,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨12621536978780547,[0, 6, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨19826256879721750,[0, 9, 6, 2, 7, 10, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30386 : CornerProof.Search := (.branch (1,3) .done .done)
def c30390 : Cut := ⟨30390,[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(0,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f30390 : AnnotatedLeaf := [⟨⟨6068971234203068,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7998439631530937,[0, 9, 6, 2, 7, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨5038866350199128,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4922805056979683,[0, 2, 7, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48028511765015118,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30390 : CornerProof.Search := (.branch (1,1) .done .done)
def cuts : List Cut := [c30198,c30290,c30298,c30300,c30306,c30376,c30386,c30390]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30198,t30198,c30198.box),(f30290,t30290,c30290.box),(f30298,t30298,c30298.box),(f30300,t30300,c30300.box),(f30306,t30306,c30306.box),(f30376,t30376,c30376.box),(f30386,t30386,c30386.box),(f30390,t30390,c30390.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30198 : FifthStrict.CornerKernel.rawCheck f30198 t30198 c30198.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30198 : StrictCut c30198 := physical c30198 f30198 t30198 check30198
theorem check30290 : FifthStrict.CornerKernel.rawCheck f30290 t30290 c30290.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30290 : StrictCut c30290 := physical c30290 f30290 t30290 check30290
theorem check30298 : FifthStrict.CornerKernel.rawCheck f30298 t30298 c30298.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30298 : StrictCut c30298 := physical c30298 f30298 t30298 check30298
theorem check30300 : FifthStrict.CornerKernel.rawCheck f30300 t30300 c30300.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30300 : StrictCut c30300 := physical c30300 f30300 t30300 check30300
theorem check30306 : FifthStrict.CornerKernel.rawCheck f30306 t30306 c30306.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30306 : StrictCut c30306 := physical c30306 f30306 t30306 check30306
theorem check30376 : FifthStrict.CornerKernel.rawCheck f30376 t30376 c30376.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30376 : StrictCut c30376 := physical c30376 f30376 t30376 check30376
theorem check30386 : FifthStrict.CornerKernel.rawCheck f30386 t30386 c30386.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30386 : StrictCut c30386 := physical c30386 f30386 t30386 check30386
theorem check30390 : FifthStrict.CornerKernel.rawCheck f30390 t30390 c30390.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30390 : StrictCut c30390 := physical c30390 f30390 t30390 check30390
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30198
  · exact area30290
  · exact area30298
  · exact area30300
  · exact area30306
  · exact area30376
  · exact area30386
  · exact area30390
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0178
