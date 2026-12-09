import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0191
def c242 : Cut := ⟨242,[(60131020892241743,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-10763603109415486,-8773807589955904),(-20397725950284588,-19037877553598949),(-12916323731298583,-12378143575827809),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f242 : AnnotatedLeaf := [⟨⟨30947312699599104,[0, 5, 2, 6, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨1503759069037312,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨9657835531864064,[0, 5, 2, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15411478327365888,[0, 2, 6, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14537208410061568,[8, 5, 1, 7, 4]⟩,.terminal⟩]
def t242 : CornerProof.Search := (.branch (1,1) (.branch (1,3) (.branch (0,3) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done) .done)
def c409 : Cut := ⟨409,[(70152857707615368,70742377520284405),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,7139204082599604),(-1076360310941549,0)]⟩
def f409 : AnnotatedLeaf := [⟨⟨35389870877116928,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨26662450752505088,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨4712535490150400,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨3400706291804160,[3, 4, 12, 0, 8, 2, 5]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1892030626351360,[0, 5, 3, 7]⟩,.terminal⟩]
def t409 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (0,3) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done) .done)
def c872 : Cut := ⟨872,[(60131020892241743,60720540704910780),(332489174345336692,334257733783343802),(3316048946263331,3537118876014220),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f872 : AnnotatedLeaf := [⟨⟨12505987169895424,[12, 0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨26150088960790528,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨10122632364692992,[0, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩,⟨⟨10181501081618432,[0, 2, 7, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨13097384460930560,[12, 0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t872 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done))))
def c903 : Cut := ⟨903,[(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-807270233206162,-672725194338469)]⟩
def f903 : AnnotatedLeaf := [⟨⟨13011050101854720,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10832552401378560,[10, 1, 11, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24801085665416192,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16764884464546304,[10, 1, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6648021404732160,[12, 0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t903 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,1) .done (.branch (0,0) .done (.branch (0,1) .done .done))) .done))
def c930 : Cut := ⟨930,[(61310060517579817,63668139768255964),(337794852659358022,338236992518859799),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-4843621399236970,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,-807270233206162)]⟩
def f930 : AnnotatedLeaf := [⟨⟨23341409757634304,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨17655202896662272,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12928388432295936,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9174860272886016,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8957732678449408,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩]
def t930 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (2,1) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done))
def c949 : Cut := ⟨949,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-4843621399236970,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-3059658892542689,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f949 : AnnotatedLeaf := [⟨⟨20111208233433088,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19642995711056384,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14822586602627072,[1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14034882960294400,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3445920530516992,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩]
def t949 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))
def c1159 : Cut := ⟨1159,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195),(0,339962099171409),(-5381801554707744,-4843621399236970),(-339962099171410,0),(-2152720621883098,-1076360310941549)]⟩
def f1159 : AnnotatedLeaf := [⟨⟨26209191384716800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨20033936495468800,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨23398871841391360,[12, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨592349108965376,[0, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1823245207385600,[12, 0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t1159 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done (.branch (1,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)))
def c1391 : Cut := ⟨1391,[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-6189071787913905),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f1391 : AnnotatedLeaf := [⟨⟨27400465508615936,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨5279084469619712,[1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨30588680612525824,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8266298586975744,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨523064860190720,[2, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t1391 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done) .done)
def cuts : List Cut := [c242,c409,c872,c903,c930,c949,c1159,c1391]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f242,t242,c242.box),(f409,t409,c409.box),(f872,t872,c872.box),(f903,t903,c903.box),(f930,t930,c930.box),(f949,t949,c949.box),(f1159,t1159,c1159.box),(f1391,t1391,c1391.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check242 : FifthStrict.CornerKernel.rawCheck f242 t242 c242.box = true := check_of_batch batchCheckOK 0 rfl
theorem area242 : StrictCut c242 := physical c242 f242 t242 check242
theorem check409 : FifthStrict.CornerKernel.rawCheck f409 t409 c409.box = true := check_of_batch batchCheckOK 1 rfl
theorem area409 : StrictCut c409 := physical c409 f409 t409 check409
theorem check872 : FifthStrict.CornerKernel.rawCheck f872 t872 c872.box = true := check_of_batch batchCheckOK 2 rfl
theorem area872 : StrictCut c872 := physical c872 f872 t872 check872
theorem check903 : FifthStrict.CornerKernel.rawCheck f903 t903 c903.box = true := check_of_batch batchCheckOK 3 rfl
theorem area903 : StrictCut c903 := physical c903 f903 t903 check903
theorem check930 : FifthStrict.CornerKernel.rawCheck f930 t930 c930.box = true := check_of_batch batchCheckOK 4 rfl
theorem area930 : StrictCut c930 := physical c930 f930 t930 check930
theorem check949 : FifthStrict.CornerKernel.rawCheck f949 t949 c949.box = true := check_of_batch batchCheckOK 5 rfl
theorem area949 : StrictCut c949 := physical c949 f949 t949 check949
theorem check1159 : FifthStrict.CornerKernel.rawCheck f1159 t1159 c1159.box = true := check_of_batch batchCheckOK 6 rfl
theorem area1159 : StrictCut c1159 := physical c1159 f1159 t1159 check1159
theorem check1391 : FifthStrict.CornerKernel.rawCheck f1391 t1391 c1391.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1391 : StrictCut c1391 := physical c1391 f1391 t1391 check1391
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area242
  · exact area409
  · exact area872
  · exact area903
  · exact area930
  · exact area949
  · exact area1159
  · exact area1391
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0191
