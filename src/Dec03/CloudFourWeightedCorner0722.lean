import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0722
def c30592 : Cut := ⟨30592,[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f30592 : AnnotatedLeaf := [⟨⟨13222577080813466,[0, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨26019937903695884,[0, 2, 10, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9320301534453993,[0, 9, 5, 1, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23494777518964591,[5, 1, 3, 7, 12, 0, 9, 8]⟩,(.rotate 1 .terminal)⟩]
def t30592 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))
def c30600 : Cut := ⟨30600,[(66026219018932111,68384298269608258),(88427971900355503,99039328528398163),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f30600 : AnnotatedLeaf := [⟨⟨23998851446082927,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14316122191184338,[0, 8, 5, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1068872878402661,[0, 9, 5, 10, 1, 3, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨32673747522258008,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩]
def t30600 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (2,1) (.branch (0,3) .done .done) .done)) .done)
def c30613 : Cut := ⟨30613,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-17678029156913310,-16998104958570491),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f30613 : AnnotatedLeaf := [⟨⟨13234764614038665,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25432515101669065,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25353076215928267,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨8037238106291937,[9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30613 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done)) .done)
def c30614 : Cut := ⟨30614,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,10611356628042660),(-16998104958570491,-16318180760227671),(8610882487532388,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f30614 : AnnotatedLeaf := [⟨⟨13234764614038665,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨25432515101669065,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨25353076215928267,[4, 7, 12, 0, 2, 5, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨8037238106291937,[9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30614 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def c30906 : Cut := ⟨30906,[(61310060517579817,62489100142917890),(208690013684838987,210458573122846097),(4863538454519552,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-9471117574372219,-8610882487532389),(2719696793371278,2889677842956982),(-1883630544147711,-1749085505280018)]⟩
def f30906 : AnnotatedLeaf := [⟨⟨22929710369315257,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37297977975173864,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨480777923138656,[0, 7, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11349127770300157,[0, 7, 8, 10, 1, 11, 6, 12]⟩,.terminal⟩]
def t30906 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done))
def c30909 : Cut := ⟨30909,[(61310060517579817,66026219018932111),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]⟩
def f30909 : AnnotatedLeaf := [⟨⟨21983873887177318,[2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28675529451164854,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2867549680907475,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18530641018678287,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30909 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))
def c30950 : Cut := ⟨30950,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(10763603109415485,12916323731298582),(10878787173485113,13598483966856391),(8610882487532388,16905551032268436),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f30950 : AnnotatedLeaf := [⟨⟨23988646361384900,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4903615399111442,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12614266511657308,[4, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30551065765774284,[0, 8, 1, 11, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t30950 : CornerProof.Search := (.branch (1,3) (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done)
def c31054 : Cut := ⟨31054,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-4265632305364001,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f31054 : AnnotatedLeaf := [⟨⟨39313657375045403,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2554619979132195,[2, 10, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7543249936495901,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22646066747254435,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31054 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,0) .done (.branch (0,1) .done .done))) .done)
def cuts : List Cut := [c30592,c30600,c30613,c30614,c30906,c30909,c30950,c31054]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30592,t30592,c30592.box),(f30600,t30600,c30600.box),(f30613,t30613,c30613.box),(f30614,t30614,c30614.box),(f30906,t30906,c30906.box),(f30909,t30909,c30909.box),(f30950,t30950,c30950.box),(f31054,t31054,c31054.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30592 : FifthStrict.CornerKernel.rawCheck f30592 t30592 c30592.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30592 : StrictCut c30592 := physical c30592 f30592 t30592 check30592
theorem check30600 : FifthStrict.CornerKernel.rawCheck f30600 t30600 c30600.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30600 : StrictCut c30600 := physical c30600 f30600 t30600 check30600
theorem check30613 : FifthStrict.CornerKernel.rawCheck f30613 t30613 c30613.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30613 : StrictCut c30613 := physical c30613 f30613 t30613 check30613
theorem check30614 : FifthStrict.CornerKernel.rawCheck f30614 t30614 c30614.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30614 : StrictCut c30614 := physical c30614 f30614 t30614 check30614
theorem check30906 : FifthStrict.CornerKernel.rawCheck f30906 t30906 c30906.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30906 : StrictCut c30906 := physical c30906 f30906 t30906 check30906
theorem check30909 : FifthStrict.CornerKernel.rawCheck f30909 t30909 c30909.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30909 : StrictCut c30909 := physical c30909 f30909 t30909 check30909
theorem check30950 : FifthStrict.CornerKernel.rawCheck f30950 t30950 c30950.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30950 : StrictCut c30950 := physical c30950 f30950 t30950 check30950
theorem check31054 : FifthStrict.CornerKernel.rawCheck f31054 t31054 c31054.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31054 : StrictCut c31054 := physical c31054 f31054 t31054 check31054
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30592
  · exact area30600
  · exact area30613
  · exact area30614
  · exact area30906
  · exact area30909
  · exact area30950
  · exact area31054
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0722
