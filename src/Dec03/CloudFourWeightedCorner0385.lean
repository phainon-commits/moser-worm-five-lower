import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0385
def c18478 : Cut := ⟨18478,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,10611356628042660),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f18478 : AnnotatedLeaf := [⟨⟨2137634932225692,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15490571982873927,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14824168004943639,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨22802152286967060,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16803066830917616,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18478 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done .done) .done)
def c18828 : Cut := ⟨18828,[(9432317002704587,14148475504056880),(367860363105478894,396157314113592655),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f18828 : AnnotatedLeaf := [⟨⟨4552126453787368,[0, 2, 3, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨10537795434345296,[2, 10, 1, 11, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨5705141200920900,[0, 9, 6, 3, 10, 1, 11, 4, 5]⟩,(.cut 2 8 true (.side 3 true) (.cut 3 6 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨17618049460471251,[0, 2, 3, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33644481488403119,[0, 9, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t18828 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) .done .done))
def c18951 : Cut := ⟨18951,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f18951 : AnnotatedLeaf := [⟨⟨25380300151416549,[0, 9, 8, 2, 10, 3, 1, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9196748917585582,[0, 2, 10, 3, 1, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6015127133806949,[0, 9, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨22096469570411509,[0, 9, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9368948264707344,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t18951 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done .done))
def c19042 : Cut := ⟨19042,[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19042 : AnnotatedLeaf := [⟨⟨12263525079550259,[0, 8, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24932558376426309,[0, 2, 1, 7, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15309739328043147,[0, 8, 5, 1, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3932958530658993,[0, 9, 5, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15618812723249226,[0, 2, 10, 1, 3, 7, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t19042 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c19191 : Cut := ⟨19191,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(4421398595017775,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19191 : AnnotatedLeaf := [⟨⟨1277418003899560,[0, 9, 2, 3, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨9341484881834075,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45188346708030628,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨6097017490954510,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10153326953209161,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t19191 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done .done))
def c19254 : Cut := ⟨19254,[(63078619955586927,63668139768255964),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-6996342021120067,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f19254 : AnnotatedLeaf := [⟨⟨14147231728780798,[0, 9, 7, 8, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14335609014570391,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19350402147580547,[0, 9, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10417390797587620,[0, 9, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13806960349408578,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19254 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c19339 : Cut := ⟨19339,[(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19339 : AnnotatedLeaf := [⟨⟨7433280399709703,[5, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨9581741411127303,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20612677845166467,[0, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12318787009748980,[9, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22111107372175482,[5, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19339 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done .done) .done)
def c19509 : Cut := ⟨19509,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f19509 : AnnotatedLeaf := [⟨⟨3882839739749999,[0, 6, 2, 7, 12, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23408576604484087,[0, 6, 2, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11436179036447903,[0, 2, 7, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8819740342987411,[0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24510258314258533,[2, 7, 12, 1, 4, 10, 0, 6]⟩,(.rotate 4 .terminal)⟩]
def t19509 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c18478,c18828,c18951,c19042,c19191,c19254,c19339,c19509]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18478,t18478,c18478.box),(f18828,t18828,c18828.box),(f18951,t18951,c18951.box),(f19042,t19042,c19042.box),(f19191,t19191,c19191.box),(f19254,t19254,c19254.box),(f19339,t19339,c19339.box),(f19509,t19509,c19509.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18478 : FifthStrict.CornerKernel.rawCheck f18478 t18478 c18478.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18478 : StrictCut c18478 := physical c18478 f18478 t18478 check18478
theorem check18828 : FifthStrict.CornerKernel.rawCheck f18828 t18828 c18828.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18828 : StrictCut c18828 := physical c18828 f18828 t18828 check18828
theorem check18951 : FifthStrict.CornerKernel.rawCheck f18951 t18951 c18951.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18951 : StrictCut c18951 := physical c18951 f18951 t18951 check18951
theorem check19042 : FifthStrict.CornerKernel.rawCheck f19042 t19042 c19042.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19042 : StrictCut c19042 := physical c19042 f19042 t19042 check19042
theorem check19191 : FifthStrict.CornerKernel.rawCheck f19191 t19191 c19191.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19191 : StrictCut c19191 := physical c19191 f19191 t19191 check19191
theorem check19254 : FifthStrict.CornerKernel.rawCheck f19254 t19254 c19254.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19254 : StrictCut c19254 := physical c19254 f19254 t19254 check19254
theorem check19339 : FifthStrict.CornerKernel.rawCheck f19339 t19339 c19339.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19339 : StrictCut c19339 := physical c19339 f19339 t19339 check19339
theorem check19509 : FifthStrict.CornerKernel.rawCheck f19509 t19509 c19509.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19509 : StrictCut c19509 := physical c19509 f19509 t19509 check19509
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18478
  · exact area18828
  · exact area18951
  · exact area19042
  · exact area19191
  · exact area19254
  · exact area19339
  · exact area19509
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0385
