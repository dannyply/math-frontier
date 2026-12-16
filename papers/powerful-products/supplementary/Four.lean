import Primes
import Soundness
namespace E137Cert
set_option maxRecDepth 4096
def Four : List ℕ := [242,
  228167522,
  214682365584962,
  1496855645842794362,
  201994208413931878802,
  37751187544696502855525574,
  53261539248665717071305866,
  190055946708036994535929682,
  8879073977749098914809658738,
  125562190647884085305306464374,
  178823260145496597876453234526082,
  81627295053490267986463853396084418,
  8,
  288,
  9800,
  235224,
  332928,
  465124,
  1825200,
  11309768,
  384199200,
  592192224,
  13051463048,
  221322261600,
  443365544448,
  865363202000,
  8192480787000,
  13325427460800,
  15061377048200,
  511643454094368,
  1558709801289000,
  17380816062160328,
  208241673295152024,
  590436102659356800,
  1402766523033033600,
  1610006506595061124,
  20057446674355970888,
  97286307456665386800,
  117725514040791821024,
  161461422688535037152,
  681362750825443653408,
  23146276081390728245000,
  195934173919840627286400,
  786292024016459316676608,
  2995413885506232668808000,
  26710782540478226038759688,
  268466965781489327399148000,
  572997580527574550955733568,
  710268068052224243856403200,
  907380314352243226001152800,
  3322829710916250618861165024,
  9482766332091483269809558224,
  30824219905435791458000435528,
  184354072372621964859224505624,
  1047116096470464666346013655168,
  2130548494946799848717665989136,
  5572961543154964861345352253124,
  9718304978537581699085289156000,
  35571123060090362864306463840200,
  1162834202118564035131803216645888,
  1208371067946601872720073756911648,
  5185526531771717577687859533630000,
  41049045187124373309618201271155848,
  173458377987059327318194778265794400,
  1394459165294282090654298769462387200,
  10368483805113730400717798943564818000,
  47370562574818466708936539960450008968,
  9800,
  865363202000,
  161461422688535037152,
  44774854379271411183392,
  242,
  23762,
  453962,
  2328482,
  228167522,
  22358088722,
  2190864527282,
  214682365584962,
  21036680962799042,
  1496855645842794362,
  2061380051988721202,
  201994208413931878802,
  19793371044513335401442,
  1939548368153892937462562,
  53261539248665717071305866,
  190055946708036994535929682,
  18623543229019471571583646322,
  1824917180497200177020661409922,
  4935598919496937610939297113562,
  178823260145496597876453234526082,
  17522854577078169391715396322146162,
  1717060925293515103790232386335797842,
  168254447824187402002051058464586042402,
  387911222625857143928526864875853374450,
  16487218825845071881097213497143096357602,
  1615579190484992856945524871661558857002642]
theorem Four_size : Four.length = 97 := by decide +kernel
theorem Four_hits : ∀ x ∈ Four, Hit 5 (x - 1) := by
  intro x hx
  simp only [Four, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨241, p241, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, p47, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨3167, p3167, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨201994208413931878801, p201994208413931878801, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, p13, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, p5, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨61729, p61729, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨521, p521, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨211, p211, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨383, p383, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨43441, p43441, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨41, p41, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨71, p71, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨227, p227, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1153, p1153, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2713, p2713, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨37591, p37591, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨151, p151, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨13325427460799, p13325427460799, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨103, p103, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨239, p239, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1151, p1151, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, p47, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨208241673295152023, p208241673295152023, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨41, p41, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨41, p41, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨79, p79, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨6291487, p6291487, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨75659, p75659, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨424577, p424577, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨370385962041286630031, p370385962041286630031, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨28591, p28591, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨953, p953, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨530641, p530641, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨41, p41, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨53719847633183, p53719847633183, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1319, p1319, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨8039, p8039, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, p5, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, p13, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨6449, p6449, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨2297, p2297, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨31, p31, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨80259937, p80259937, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1954367, p1954367, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨239, p239, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨46558679, p46558679, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨41, p41, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨37591, p37591, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨75659, p75659, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, p17, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨241, p241, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23761, p23761, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨453961, p453961, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, p73, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨22358088721, p22358088721, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨47, p47, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨32063, p32063, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨3167, p3167, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨409, p409, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨201994208413931878801, p201994208413931878801, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨599, p599, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨99611141951, p99611141951, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, p5, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨61729, p61729, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨71, p71, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨8543, p8543, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨383, p383, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨8783, p8783, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨263, p263, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, p7, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨71, p71, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨73, p73, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms Four_hits
end E137Cert
