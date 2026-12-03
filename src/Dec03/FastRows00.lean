import Dec03.FastScope
import Coverage.GlobalData.FiveArea_0003
import Coverage.GlobalData.FiveArea_0004
import Coverage.GlobalData.FiveArea_0007
import Coverage.GlobalData.FiveArea_0008
import Coverage.GlobalData.FiveArea_0012
import Coverage.GlobalData.FiveArea_0013
import Coverage.GlobalData.FiveArea_0019
import Coverage.GlobalData.FiveArea_0021
open MoserWorm WormCoverage WormCoverage.GlobalData
namespace FifthStrict.Endpoint
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FastRows00
def b292 : Box := [(57772941641565597,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-5919981710178518,-5381801554707744),(-20690987207508043,-16318180760227671),(-10960374384334558,-8610882487532389),(-8159090380113836,-5439393586742557),(0,3135510544086695)]
theorem cert292 : fast b292 := .inr (.inr (.inr ⟨(4,5,0,1),by decide +kernel⟩))
def b333 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-3197232917411763,0),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(0,4305441243766194)]
theorem cert333 : fast b333 := .inr (.inr (.inr ⟨(0,11,5,7),by decide +kernel⟩))
def b350 : Box := [(58951981266903670,61310060517579817),(99039328528398163,106113566280426603),(0,7074237752028440),(19037877553598947,21757574346970226),(-7145839190894615,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6007450261853336),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]
theorem cert350 : fast b350 := .inr (.inr (.inr ⟨(0,3,2,4),by decide +kernel⟩))
def b6291 : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-15248454071393253,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]
theorem cert6291 : fast b6291 := .inr (.inr (.inr ⟨(6,8,0,1),by decide +kernel⟩))
def b16436 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12010486996071851,-8610882487532389),(10878787173485113,13598483966856391),(-15811940853890148,-12916323731298583),(8159090380113834,10878787173485113),(-2152720621883098,0)]
theorem cert16436 : fast b16436 := .inr (.inr (.inr ⟨(0,11,5,7),by decide +kernel⟩))
def b16441 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12103050019645152,-8610882487532389),(10878787173485113,13598483966856391),(-15811940853890148,-12916323731298583),(8159090380113834,10878787173485113),(-2152720621883098,0)]
theorem cert16441 : fast b16441 := .inr (.inr (.inr ⟨(0,11,5,7),by decide +kernel⟩))
def b16973 : Box := [(58951981266903670,61310060517579817),(70742377520284402,77816615272312842),(0,7074237752028440),(-2719696793371279,0),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-2152720621883098,0)]
theorem cert16973 : fast b16973 := .inr (.inl (by decide +kernel))
def b21122 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,-756175994713717),(16318180760227669,21757574346970226),(-9439659390543080,-8610882487532389),(5439393586742556,10878787173485113),(0,4305441243766194)]
theorem cert21122 : fast b21122 := .inr (.inr (.inr ⟨(0,11,5,7),by decide +kernel⟩))
def b21125 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(0,4305441243766194)]
theorem cert21125 : fast b21125 := .inr (.inr (.inr ⟨(0,11,5,7),by decide +kernel⟩))
def b21127 : Box := [(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-7199720256836475,-4305441243766195),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(0,3904494055564714)]
theorem cert21127 : fast b21127 := .inr (.inr (.inr ⟨(0,11,5,7),by decide +kernel⟩))
def b28959 : Box := [(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-13651677963639101,-12916323731298583),(5439393586742556,8158641101015009),(-2152720621883098,0)]
theorem cert28959 : fast b28959 := .inr (.inr (.inr ⟨(0,11,5,7),by decide +kernel⟩))
def b34146 : Box := [(70742377520284405,73100456770960552),(21222713256085320,28296951008113761),(0,3537118876014220),(-27196967933712784,-25837119537027145),(-6458161865649292,-4305441243766195),(-21757574346970227,-19037877553598949),(-10450314704937085,-8610882487532389),(-8839014578456656,-8159090380113836),(0,2152720621883097)]
theorem cert34146 : fast b34146 := .inr (.inr (.inr ⟨(5,7,1,4),by decide +kernel⟩))
def r3_247 : Row := (FiveArea_0003[247]?).getD ⟨[],#[],.retained 0⟩
theorem cr3_247 : r3_247.cuts.toList = [b16973] := by rfl
theorem ruler3_247 : ∀ b ∈ r3_247.cuts.toList, fast b := by
  intro b selected
  rw [cr3_247] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert16973
def r4_21 : Row := (FiveArea_0004[21]?).getD ⟨[],#[],.retained 0⟩
theorem cr4_21 : r4_21.cuts.toList = [b34146] := by rfl
theorem ruler4_21 : ∀ b ∈ r4_21.cuts.toList, fast b := by
  intro b selected
  rw [cr4_21] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert34146
def r4_98 : Row := (FiveArea_0004[98]?).getD ⟨[],#[],.retained 0⟩
theorem cr4_98 : r4_98.cuts.toList = [b292] := by rfl
theorem ruler4_98 : ∀ b ∈ r4_98.cuts.toList, fast b := by
  intro b selected
  rw [cr4_98] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert292
def r7_106 : Row := (FiveArea_0007[106]?).getD ⟨[],#[],.retained 0⟩
theorem cr7_106 : r7_106.cuts.toList = [b333] := by rfl
theorem ruler7_106 : ∀ b ∈ r7_106.cuts.toList, fast b := by
  intro b selected
  rw [cr7_106] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert333
def r8_16 : Row := (FiveArea_0008[16]?).getD ⟨[],#[],.retained 0⟩
theorem cr8_16 : r8_16.cuts.toList = [b28959] := by rfl
theorem ruler8_16 : ∀ b ∈ r8_16.cuts.toList, fast b := by
  intro b selected
  rw [cr8_16] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert28959
def r12_126 : Row := (FiveArea_0012[126]?).getD ⟨[],#[],.retained 0⟩
theorem cr12_126 : r12_126.cuts.toList = [b16436] := by rfl
theorem ruler12_126 : ∀ b ∈ r12_126.cuts.toList, fast b := by
  intro b selected
  rw [cr12_126] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert16436
def r12_129 : Row := (FiveArea_0012[129]?).getD ⟨[],#[],.retained 0⟩
theorem cr12_129 : r12_129.cuts.toList = [b16441] := by rfl
theorem ruler12_129 : ∀ b ∈ r12_129.cuts.toList, fast b := by
  intro b selected
  rw [cr12_129] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert16441
def r13_137 : Row := (FiveArea_0013[137]?).getD ⟨[],#[],.retained 0⟩
theorem cr13_137 : r13_137.cuts.toList = [b350] := by rfl
theorem ruler13_137 : ∀ b ∈ r13_137.cuts.toList, fast b := by
  intro b selected
  rw [cr13_137] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert350
def r19_87 : Row := (FiveArea_0019[87]?).getD ⟨[],#[],.retained 0⟩
theorem cr19_87 : r19_87.cuts.toList = [b21122] := by rfl
theorem ruler19_87 : ∀ b ∈ r19_87.cuts.toList, fast b := by
  intro b selected
  rw [cr19_87] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert21122
def r19_90 : Row := (FiveArea_0019[90]?).getD ⟨[],#[],.retained 0⟩
theorem cr19_90 : r19_90.cuts.toList = [b21125] := by rfl
theorem ruler19_90 : ∀ b ∈ r19_90.cuts.toList, fast b := by
  intro b selected
  rw [cr19_90] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert21125
def r19_92 : Row := (FiveArea_0019[92]?).getD ⟨[],#[],.retained 0⟩
theorem cr19_92 : r19_92.cuts.toList = [b21127] := by rfl
theorem ruler19_92 : ∀ b ∈ r19_92.cuts.toList, fast b := by
  intro b selected
  rw [cr19_92] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert21127
def r21_228 : Row := (FiveArea_0021[228]?).getD ⟨[],#[],.retained 0⟩
theorem cr21_228 : r21_228.cuts.toList = [b6291] := by rfl
theorem ruler21_228 : ∀ b ∈ r21_228.cuts.toList, fast b := by
  intro b selected
  rw [cr21_228] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl
  · exact cert6291
def actualRows : List Row := [r3_247,r4_21,r4_98,r7_106,r8_16,r12_126,r12_129,r13_137,r19_87,r19_90,r19_92,r21_228]
theorem signedRows : AllRows actualRows := by
  apply rows_of_fast
  intro r selected
  simp only [actualRows,List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruler3_247
  · exact ruler4_21
  · exact ruler4_98
  · exact ruler7_106
  · exact ruler8_16
  · exact ruler12_126
  · exact ruler12_129
  · exact ruler13_137
  · exact ruler19_87
  · exact ruler19_90
  · exact ruler19_92
  · exact ruler21_228
#print axioms signedRows
end FastRows00
end FifthStrict.Endpoint
